import Rules.FriendlyProgressFrame
import Rules.FinaleRound
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

theorem passed_aux {α : Type} {xs acc rows : List α} {row : α} {f : α → Result V}
    (ok : List.filterAuxM (fun x => do truth (← f x)) xs acc = .ok rows)
    (mem : row ∈ rows) : row ∈ acc ∨ (row ∈ xs ∧ f row = .ok (.b true)) := by
  induction xs generalizing acc with
  | nil => cases ok; exact .inl mem
  | cons x xs ih =>
    rw [List.filterAuxM] at ok
    obtain ⟨b,h,rest⟩ := ok_bind ok
    obtain ⟨v,eq,h⟩ := ok_bind h
    cases b
    · have r := ih rest
      exact r.imp_right (fun t => ⟨List.mem_cons_of_mem _ t.1,t.2⟩)
    · have r := ih rest
      rcases r with r|r
      · rcases List.mem_cons.mp r with rfl|r
        · cases v <;> cases h
          exact .inr ⟨List.mem_cons_self ..,eq⟩
        · exact .inl r
      · exact .inr ⟨List.mem_cons_of_mem _ r.1,r.2⟩

theorem passed {α : Type} {xs rows : List α} {row : α} {f : α → Result V}
    (ok : xs.filterM (fun x => do truth (← f x)) = .ok rows)
    (mem : row ∈ rows) : row ∈ xs ∧ f row = .ok (.b true) := by
  rw [List.filterM] at ok
  obtain ⟨out,aux,h⟩ := ok_bind ok
  cases h
  exact (passed_aux aux (List.mem_reverse.mp mem)).resolve_left (List.not_mem_nil)

theorem crossed {p s n l u k} (run : execute p s n l = .ok u) (pc : u.pc = pcAt k) :
    ∃ g out args, (g,out) ∈ n.node.effect.exits ∧ reaches k (g,out) ∧
      bindValues n.binding l.values = .ok args ∧
      eval p.library (restrict p.schema n.node.point (snapshot s)) (args ++ n.env) g = .ok (.b true) := by
  unfold execute at run
  obtain ⟨args,bound,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,filtered,run⟩ := ok_bind run
  obtain ⟨⟨g,out⟩,single,run⟩ := ok_bind run
  obtain ⟨result,transferEq,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  obtain ⟨mem,hit⟩ := passed (f := fun r : E × Exit =>
    eval p.library (restrict p.schema n.node.point (snapshot s)) (args ++ n.env) r.1)
    filtered (unique_mem single)
  refine ⟨g,out,args,mem,?_,bound,hit⟩
  change result = pcAt k at pc
  rw [pc] at transferEq
  simpa [reaches] using points_to transferEq

def atPoint (s : State) (pt : Nat) := restrict program.schema pt (snapshot s)
structure Entered (s u : State) (k : String) (n : Node) : Prop where
  wrote : ∃ (n' : Normal) (l : Label), n'.node = n ∧ execute program s n' l = .ok u ∧ n'.env = [] ∧
    bindValues n'.binding l.values = .ok []
  took : ∃ g out, (g,out) ∈ n.effect.exits ∧ reaches k (g,out) ∧
    eval program.library (atPoint s n.point) [] g = .ok (.b true)

theorem previous {c first u k node} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first u) (pc : u.pc = pcAt k)
    (later : pcAt "首队长" ≠ pcAt k) (only : incoming k = [node]) (auto : node.offer = .auto) :
    ∃ s, Reach program first s ∧ s.pc = pcAt node.key ∧ Entered s u k node := by
  cases reachable with
  | initial => exact False.elim (later ((initial_pc init).symm.trans pc))
  | @extend s u l prior edge =>
    obtain ⟨n,member,norm,run⟩ := entry_predecessor edge pc
    rw [only,List.mem_singleton] at member
    obtain ⟨f,active,_,key,_,offer⟩ := normalized_offer norm
    rw [member,auto] at offer
    have binding : n.binding = .none := by
      have e : (Mode.auto,Domain.rows [[]],Bindings.none) = (n.mode,n.dom,n.binding) := Except.ok.inj offer
      exact (congrArg (fun v => v.2.2) e).symm
    have full := (Invariant.reachable_layout init prior).1
    have env := (resolve_necessary verified full (normalized_at active norm)).2.1
    have front := (Finale.round_prefix init prior).2
    obtain ⟨j,r⟩ := front.resolve_right (by rintro ⟨a,b,h⟩; rw [active] at h; cases h)
    rw [active] at r
    simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at r
    obtain ⟨g,out,args,h,d,b,v⟩ := crossed run pc
    have empty : args = [] := by
      rw [binding] at b
      cases hx : l.values <;> rw [hx] at b <;> cases b
      rfl
    subst args
    have emptyEnv : n.env = [] := env.trans (congrArg Control.Frame.env r.1)
    refine ⟨s,prior,?_,⟨n,l,member,run,emptyEnv,b⟩,g,out,?_,d,?_⟩
    · rw [← member,key,active,r.1,r.2]; rfl
    · rwa [← member]
    · rw [← member]
      rw [emptyEnv] at v
      exact v

theorem into9 : incoming "友好续行" = [slot 8] := by rfl
theorem into10 : incoming "妹妹内调" = [slot 9] := by rfl
theorem into12 : incoming "公开异规" = [slot 9] := by rfl

def exposes (pt : Nat) :=
  inspected.all fun k => (grant program.schema pt .now k).isSome
theorem allowed : [204,227,205,208].all exposes := by decide +kernel
theorem exposes_at {pt k} (p : pt ∈ [204,227,205,208]) (m : k ∈ inspected) (s : State) :
    (atPoint s pt).now.lookup k = s.now.lookup k := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp allowed pt p) k m
  obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp ok
  exact visible_lookup g _

theorem frame9 {s u k} (entry : Entered s u k (slot 9)) {pt}
    (point : pt ∈ [204,227,205,208]) : agree (atPoint s 227) (atPoint u pt) := by
  intro field read
  obtain ⟨n,l,hit,run,_⟩ := entry.wrote
  rw [exposes_at (by decide) read,exposes_at point read]
  symm
  apply untouched run
  rw [hit]
  have cross : inspected.all (fun k => k != "callTitle") := by decide
  have ne := bne_iff_ne.mp (List.all_eq_true.mp cross _ read)
  change field ∉ ["callTitle"]
  exact fun m => ne (List.mem_singleton.mp m)

end Rule.Friendly.Evidence
