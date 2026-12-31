import Protagonist.SlotPriorPanel

/-! 旧增密观察器只认数值。由实际差分表反查其唯一原键、非零新量、与旧量不等。
    是否必定增加还需查第五阶段的正式收支。 -/
namespace Joint.SlotPrior
open Support Rule Rule.Machine Rule.Deal Rule.Ledger Rule.Space.Safety
  ModuleSupport.Delta ModuleSupport.Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {r t : Row} {xs ys : Grid} {ks : List Coord} {old : Seen}

def entry (s : Seen) : Coord → Option Gain
  | ["实物",z,"密","=",n] =>
    if Make.boards.contains z && n.toNat?.isSome then
      some (Gain.mk s.cycle z ((s.live.filter (·.2 == z)).map Prod.fst))
    else none
  | _ => none

theorem active {rs : List Coord} :
    events old rs = if old.phase != "5" then [] else rs.filterMap (entry old) := rfl

theorem entry_read {row g} (h : entry old row = some g) :
    ∃ n, row = ["实物",g.area,"密","=",n] ∧ n.toNat?.isSome = true ∧ g.area ∈ boardNames ∧
      g.cycle = old.cycle ∧ g.here = (old.live.filter (·.2 == g.area)).map Prod.fst := by
  unfold entry at h
  split at h
  · rename_i z n
    split at h
    · rename_i ok
      cases h
      obtain ⟨listed,num⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨n,rfl,num,List.contains_iff_mem.mp listed,rfl,rfl⟩
    · contradiction
  · contradiction

theorem entry_key {g k} (left : Plot.GridAt r xs) (right : Plot.GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (inside : k ∈ ks) (hit : entry old (canonRow (report ys k)) = some g) :
    k = ["实物",g.area,"密"] := by
  obtain ⟨n,printed,_⟩ := entry_read hit
  have header : (canonRow (report ys k)).head? = some "实物" := by rw [printed];rfl
  rw [head_canon] at header
  have first : k.head? = some "实物" := by
    cases k with
    | nil => exact False.elim ((by decide : "=" ≠ "实物") (Option.some.inj header))
    | cons _ _ => exact header
  have size : k.length = 3 := by
    obtain ⟨⟨_,_⟩,m,rfl⟩ := List.mem_map.mp ((keys k).mp inside)
    exact (List.mem_append.mp m).elim (fun m => left.token _ _ m first) (fun m => right.token _ _ m first)
  rw [report,Plot.canonical_head first (by decide),List.append_assoc] at printed
  have eq := congrArg (List.take 3) printed
  rw [← size,List.take_left,size] at eq
  exact eq

theorem unique (left : Plot.GridAt r xs) (right : Plot.GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (once : ks.Nodup) : ((events old (changedRows xs ys ks)).map Gain.area).Nodup := by
  rw [active]
  split
  · exact List.nodup_nil
  refine (((List.mergeSort_perm _ _).symm.filterMap _).map _).nodup ?_
  unfold ModuleSupport.Delta.plain
  generalize eq : ks.filter _ = names
  have single : names.Nodup := by rw [← eq];exact List.filter_sublist.nodup once
  have sub : names ⊆ ks := by rw [← eq];exact List.filter_sublist.subset
  clear eq
  induction names with
  | nil => exact List.nodup_nil
  | cons k tail ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp single
    have subTail : tail ⊆ ks := fun _ m => sub (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.map_cons,List.filterMap_cons]
    split
    · exact ih more subTail
    · rename_i g h
      refine List.nodup_cons.mpr ⟨?_,ih more subTail⟩
      intro m
      obtain ⟨_,seen,same⟩ := List.mem_map.mp m
      obtain ⟨_,found,e⟩ := List.mem_filterMap.mp seen
      obtain ⟨_,inner,rfl⟩ := List.mem_map.mp found
      obtain ⟨j,member,rfl⟩ := List.mem_map.mp inner
      have one := entry_key left right keys (subTail member) e
      rw [same,← entry_key left right keys (sub (List.mem_cons_self ..)) h] at one
      exact fresh (one ▸ member)

def Changed (r t : Row) (z : String) := ∃ old now,
    r.lookup "tokens" = some (cells old) ∧ t.lookup "tokens" = some (cells now) ∧
    measure (z,"密") old ≠ measure (z,"密") now ∧ 0 < measure (z,"密") now

theorem reported {g} (left : Plot.GridAt r xs) (right : Plot.GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (before : Ready r) (after : Ready t) (mem : g ∈ events old (changedRows xs ys ks)) :
    old.phase = "5" ∧ g.area ∈ boardNames ∧ g.cycle = old.cycle ∧
    g.here = (old.live.filter (·.2 == g.area)).map Prod.fst ∧ Changed r t g.area := by
  rw [active] at mem
  split at mem
  · contradiction
  rename_i five
  obtain ⟨_,row,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨k,inside,changed,rfl⟩ := changed_iff.mp row
  obtain rfl := entry_key left right keys inside h
  obtain ⟨n,msg,num,onBoard,cycle,live⟩ := entry_read h
  obtain ⟨a,x,_⟩ := before
  obtain ⟨b,y,_⟩ := after
  rw [left.amount _ _ x,right.amount _ _ y] at changed
  refine ⟨by simpa using five,onBoard,cycle,live,a,b,x,y,fun eq => changed (by rw [eq]),?_⟩
  rw [report,Plot.canonical_head (tag:="实物") rfl (by decide),right.amount _ _ y] at msg
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,Plot.quoted,if_pos rfl] at msg
  have eq : "撤下" = n := List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
    (List.cons.inj msg).2).2).2).2 |>.1
  rw [← eq,Plot.absent_nat] at num
  contradiction


variable {j : Lean.Json} {first u v : State} {l : Label} {a : String}

def seen (u : State) (a : String) : Seen := (visible u a).foldl consume {}

theorem start (init : Flow.beginGame Round.program Round.extra j = .ok first) :
    seen first a = {} ∧ Accurate first.now {} := by
  constructor
  · simp [seen,visible,(Finale.initial_control init).1]
  constructor
  · intro c d p clock
    have initial := initial_time init
    have cycle := clock.1.symm.trans initial.1
    have phase := clock.2.2.symm.trans initial.2.2
    cases cycle;cases phase;exact ⟨rfl,rfl⟩
  · intro name z appeared
    have current : first.now.lookup "loc" = some (.many .seq locT []) :=
      Rule.Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    have settled : first.now.lookup "settledLoc" = some (.many .seq locT []) :=
      Rule.Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    simp [Plot.ShownAt,Plot.shown,Invariant.items,settled,current] at appeared

theorem quiet {xs} (q : QuietMsgs xs) (s : Seen) : xs.foldl consume s = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ignore : consume s x = s := by
      simp only [consume,bne_iff_ne,q x (List.mem_cons_self ..),ne_eq,not_false_eq_true,if_true]
    rw [List.foldl_cons,ignore]
    exact ih (fun y m => q y (List.mem_cons_of_mem _ m))

def Report (u v : State) (a : String) (g : Gain) :=
  Plot.fifthPhase u ∧ g.area ∈ boardNames ∧ g.cycle = toString (Rule.Progress.loopN u) ∧
    g.here = ((seen u a).live.filter (·.2 == g.area)).map Prod.fst ∧ Changed u.now v.now g.area

theorem stage (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (seat : a ∈ who)
    (reach : Reach Round.program first u) (edge : step Round.program u l = .ok v)
    (before : Accurate u.now (seen u a)) :
    Accurate v.now (seen v a) ∧ ∃ gs, (seen v a).gains = (seen u a).gains ++ gs ∧
      (gs.map Gain.area).Nodup ∧ ∀ g ∈ gs, Report u v a g := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨d,ds,pre,tail,read,dec,q,b,eq⟩ := h.placement init reach a
  rw [Rule.Source.actual_view h.node] at read
  obtain ⟨xs,ys,ks,x,y,keys,nodup,rfl⟩ := distinct_stream (current h init reach) read dec
  have old := safe reach norm lab h _ _ (by decide) x
  have new := safe reach norm lab h _ _ (by decide) y
  have next : post.now = v.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible v a = visible u a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  have left := Plot.grid_actual init reach (by decide) x h.frozen.2.2.1
  have right := Plot.grid_actual init (Reach.extend reach edge) (by decide) y next
  have built : seen v a = install (seen u a) (changedRows xs ys ks) := by
    rw [seen,moved,eq,List.append_assoc pre,List.foldl_append,List.foldl_append,quiet q]
    rcases report_shape seat (plain_intact keys old new) with ⟨nil,empty⟩|⟨args,one,rows⟩
    · rw [nil,List.nil_append,quiet b,empty,install,active]
      simp only [List.filterMap_nil,ite_self,List.append_nil,List.foldl_nil,seen]
    · rw [one,List.singleton_append,List.foldl_cons,quiet b,apply_rows,rows]
      rfl
  rw [built]
  have full := (Invariant.reachable_layout init reach).1.1
  refine ⟨before.rows left right keys full,_,rfl,unique left right keys nodup,?_⟩
  intro g m
  obtain ⟨phase,board,cycle,live,changed⟩ := reported left right keys
    (reachable_stock init reach) (reachable_stock init (Reach.extend reach edge)) m
  obtain ⟨c,d,p,time⟩ := covers_time full
  obtain ⟨round,stage⟩ := before.clock _ _ _ time
  rw [phase,beq_self_eq_true] at stage
  have same := eq_of_beq stage.symm
  subst p
  exact ⟨time.2.2,board,by simp [Rule.Progress.loopN,Invariant.nat,show u.now.lookup "loop" = some (.n c) from time.1,cycle,round],live,changed⟩

end Joint.SlotPrior
