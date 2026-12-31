import Protagonist.ModuleDisclosureOrder

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


variable {j : Lean.Json} {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {args ns x : List String} {a : String} {r : Read} {q : Query} {v : Joint.View}

def shown (args : List String) : Msg := ("揭示",args)

theorem projected (seat : a ∈ who)
    (shape : old = [reveal args] ∨ ∃ ts, old = [choice ts,reveal args]) :
    col a old = [shown args] ∨ ∃ ts, col a old = [follow ts,shown args] := by
  have ok : col a [reveal args] = [shown args] := by
    simp only [col,project,List.filter_cons,reveal,List.contains_iff_mem.mpr seat]
    rfl
  rcases shape with rfl|⟨ts,rfl⟩
  · exact .inl ok
  change col a ([choice ts] ++ [reveal args]) = _ ∨ ∃ ys, col a ([choice ts] ++ [reveal args]) = _
  rw [col_append,ok]
  by_cases m : ["0","1","2"].contains a = true
  · right;refine ⟨ts,?_⟩
    simp only [col,project,List.filter_cons,choice,m]
    rfl
  left
  simp only [col,project,List.filter_cons,choice,if_neg m,↓reduceIte]
  rfl

theorem unique_index {p i xs tail}
    (before : ∀ m ∈ xs, Prod.fst m ≠ "揭示") (last : Single tail)
    (mem : r ∈ records p i (xs ++ (shown args :: tail))) (kind : r.kind = "揭示") :
    r.index = i + xs.length := by
  have skip {p i ys} (where_ : r ∈ records p i ys) (sil : Single ys) : False := by
    obtain ⟨pre,m,more,e,rfl⟩ := (records_iff _ _ _ _).mp where_
    exact sil m (by simp [e]) kind
  rw [records_append] at mem
  rcases List.mem_append.mp mem with yes|yes
  · exact False.elim (skip yes before)
  rw [records,List.mem_cons] at yes
  rcases yes with rfl|hit
  · rfl
  exact False.elim (skip hit last)

theorem received (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (run : execute Round.program s n l = .ok u) (after : Reach Round.program u t)
    (seat : v.seat ∈ who) (mem : r ∈ slice s v.seat ms) (kind : r.kind = "揭示")
    (shape : old = [reveal args] ∨ ∃ ts, old = [choice ts,reveal args])
    (gain : (Received u v.seat).count "临时工？" "友" =
      (Received s v.seat).count "临时工？" "友" + 2)
    (nonFS : q.header.m ≠ "FS") (applicable : "AHR.R10" ∈ x) :
    (observed t q v).disclosure "AHR" x r "临时工？" = Received s v.seat := by
  obtain ⟨ns,tail,silent,ord⟩ := gain_order h init pre run shape gain
  have single := outside h seat ord
  let ds := (canon ("盘面",ns)).2
  have both : col v.seat [merged,board ns] = [group,diff ds] := by
    simp only [col,project,List.filter_cons,merged,board,List.contains_iff_mem.mpr seat]
    rfl
  have eq : visible u v.seat = visible s v.seat ++ col v.seat ms := by
    rw [h.recorded run,visible_record];rfl
  change r ∈ records (Received s v.seat) (visible s v.seat).length (col v.seat ms) at mem
  rw [ord,col_append,col_append,both] at mem eq
  have same : (col v.seat old).foldl Panel.step
      ((Received s v.seat).step (diff ds)) = (Received s v.seat).step (diff ds) :=
    (Quiet.col (h.no_panels init pre) _).fold _
  have target : Received u v.seat = (Received s v.seat).step (diff ds) := by
    rw [Received,eq,List.foldl_append,List.foldl_append,(silent.col _).fold,List.foldl_append]
    exact same
  rw [target] at gain
  rcases projected seat shape with no|⟨ts,yes⟩
  · rw [no] at mem eq
    have pos := unique_index (xs:=[group,diff ds]) (args:=args)
      (by simp +decide [group,diff]) single mem kind
    exact before (ns:=ds) applicable (source nonFS after
      (xs:=visible s v.seat ++ [group,diff ds]) (ys:=shown args :: col v.seat tail)
      (by simp only [eq,List.append_assoc,List.cons_append,List.nil_append]) (by rw [pos,List.length_append])) gain
  · rw [yes] at mem eq
    have pos := unique_index (xs:=[group,diff ds,follow ts]) (args:=args)
      (by simp +decide [group,diff,follow]) single mem kind
    exact with_follow (ns:=ds) (ts:=ts) applicable (source nonFS after
      (xs:=visible s v.seat ++ [group,diff ds,follow ts]) (ys:=shown args :: col v.seat tail)
      (by simp only [eq,List.append_assoc,List.cons_append,List.nil_append]) (by rw [pos,List.length_append])) gain

end Joint.ModuleSupport.Disclosure
