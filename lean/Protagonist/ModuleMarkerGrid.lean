import Protagonist.ModuleEvaluate
import Protagonist.ModuleSupplies

namespace Joint.ModuleSupport.Markers
open Rule Rule.Space.Safety Rule.Space.Cost Rule.Machine Rule.Deal Rule.Deal.Evidence
  Rule.Casting Rule.Progress Joint.Plot Origin Delta
open Rule.Death (eval_at_bin eval_cond)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
variable {lib : Library} {snap : Snapshot} {w : Rule.View} {k : String}
  {xs ys : Grid} {ds cs : Coord}

def rowExpr (w : Rule.View) (k : String) :=
  (empty (E.field w k)).cond (E.empty .seq History.rowT)
    (E.one .seq ((fields [txt "标志",txt k]).pair
      (collect "标" (E.field w k) Casting.textT (Deal.text (v "标")))))

def markRow (k : String) (ns : Coord) : Grid :=
  if ns.isEmpty then [] else [(["标志",k],ns)]

theorem row_eval (k : String) (ns : Coord)
    (read : eval lib snap unitEnv (.field w k) = .ok (.many .seq cardT (ns.map (V.key "卡")))) :
    eval lib snap unitEnv (rowExpr w k) = .ok (table (markRow k ns)) := by
  have label : eval lib snap unitEnv (fields [txt "标志",txt k]) = .ok (words ["标志",k]) := by
    simp [fields,txt,E.key,E.empty,E.one,E.cat,eval,Bind.bind,Except.bind,Pure.pure,
      Except.pure,Unary.apply,Binary.apply,V.pack,arrange,words];rfl
  have data : eval lib snap unitEnv (collect "标" (.field w k) Casting.textT (Deal.text (v "标"))) =
      .ok (words ns) := by
    refine Real.collect_eval read ?_
    intro x _ prev
    rw [Deal.text,eval.eq_4,v,eval.eq_2];rfl
  have noRows : eval lib snap unitEnv (empty (.field w k)) = .ok (.b ns.isEmpty) := by
    rw [empty,E.eq,E.size,E.n,eval.eq_5,eval.eq_4,read,eval.eq_1]
    cases ns <;> simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]
  rw [rowExpr,eval_cond noRows,markRow]
  split
  · rw [E.empty,eval.eq_1];rfl
  · rw [E.one,eval.eq_4,E.pair,eval_at_bin _ label data];rfl

theorem part (w : Rule.View) : partFor w "标志" ((panelParts w)[12]'(by exact (by decide : 12 < 13))) :=
  part_index (i:=12) w (by decide) (by decide +kernel)

theorem rows (visible : w ≠ Rule.View.past) (showing : Display snap w xs)
    (mode : ModuleLL snap.now)
    (death : (side snap w).lookup "死亡" = some (.many .seq cardT (ds.map (V.key "卡"))))
    (contacts : (side snap w).lookup "沟通" = some (.many .seq cardT (cs.map (V.key "卡")))) :
    ∀ k u : Coord, k.head? = some "标志" →
      ((k,u) ∈ xs ↔ (k,u) ∈ markRow "死亡" ds ++ markRow "沟通" cs) := by
  obtain ⟨lib,out,run,exactRows⟩ := at_part showing (part w)
  have ok : eval lib (Rule.Source.view snap) unitEnv (moduleIs "LL") = .ok (.b true) := by
    have e := panel_field (s:=snap) (w:=.now) (k:="m") (t:=scopeT) (by decide) (by decide +kernel) mode lib
    rw [moduleIs,f,E.eq,eval.eq_5,e,E.key,eval.eq_1]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]
  have left := row_eval "死亡" ds (panel_field visible (t := seqT cardT)
    (by cases w <;> first | contradiction | decide +kernel) death lib)
  have right := row_eval "沟通" cs (panel_field visible (t := seqT cardT)
    (by cases w <;> first | contradiction | decide +kernel) contacts lib)
  change eval lib _ _ (.cond (moduleIs "LL") ((rowExpr w "死亡").cat
    ((rowExpr w "沟通").cat (.empty .seq History.rowT))) (.empty .seq History.rowT)) = _ at run
  have eq : out = table (markRow "死亡" ds ++ markRow "沟通" cs) := by
    rw [eval_cond ok,if_pos rfl,E.cat,eval.eq_5,left,E.cat,eval.eq_5,right,E.empty,eval.eq_1] at run
    simp only [table,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,V.pack,arrange,
      List.map_append,List.append_nil,Except.ok.injEq] at run ⊢
    exact run.symm
  rw [eq] at exactRows
  exact fun k u e => (exactRows k u e).trans cell_member

def count (xs : Grid) (k : String) :=
  (((value xs ["标志",k]).mergeSort).filter (· != "撤下")).length

def shown (ns : Coord) := if ns.isEmpty then ["撤下"] else ns

theorem read_count (ns : Coord) (clean : "撤下" ∉ ns)
    (eq : value xs ["标志",k] = shown ns) : count xs k = ns.length := by
  rw [count,eq,shown]
  cases ns with
  | nil => simp
  | cons a ns =>
    have filtered : ((a::ns).mergeSort).filter (· != "撤下") = (a::ns).mergeSort := by
      apply List.filter_eq_self.mpr
      intro x m
      exact bne_iff_ne.mpr (fun e => clean (e ▸ List.mem_mergeSort.mp m))
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,filtered,List.length_mergeSort]

theorem decode {ns : Coord}
    (data : ∀ u, (["标志",k],u) ∈ xs ↔ ns.isEmpty = false ∧ u = ns) :
    value xs ["标志",k] = shown ns := by
  unfold shown
  split
  · rename_i blank
    rcases value_mem xs ["标志",k] ["撤下"] with same | m
    · exact same
    · exact False.elim (by have e := ((data _).mp m).1;rw [blank] at e; contradiction)
  · rename_i some
    exact value_of ((data ns).mpr ⟨Bool.eq_false_iff.mpr some,rfl⟩) (fun _ m => ((data _).mp m).2)

structure Recorded (w : Row) (xs : Grid) : Prop where
  size : headed xs "标志" 2
  death : count xs "死亡" = (Invariant.items w "死亡").length
  contact : count xs "沟通" = (Invariant.items w "沟通").length

theorem recorded (visible : w ≠ Rule.View.past) (showing : Display snap w xs)
    (mode : ModuleLL snap.now)
    (death : (side snap w).lookup "死亡" = some (.many .seq cardT (ds.map (V.key "卡"))))
    (contacts : (side snap w).lookup "沟通" = some (.many .seq cardT (cs.map (V.key "卡"))))
    (d : "撤下" ∉ ds) (c : "撤下" ∉ cs) : Recorded (side snap w) xs := by
  have both := rows visible showing mode death contacts
  have dx : value xs ["标志","死亡"] = shown ds := by
    apply decode
    intro u
    rw [both _ _ rfl]
    cases ds <;> cases cs <;> simp [markRow]
  have cx : value xs ["标志","沟通"] = shown cs := by
    apply decode
    intro u
    rw [both _ _ rfl]
    cases ds <;> cases cs <;> simp [markRow]
  refine ⟨?_,by simp [read_count ds d dx,Invariant.items,death],
    by simp [read_count cs c cx,Invariant.items,contacts]⟩
  intro k u mem label
  rw [both _ _ label] at mem
  rcases List.mem_append.mp mem with h | h
  all_goals
    unfold markRow at h
    split at h
    · contradiction
    · cases List.mem_singleton.mp h;rfl

theorem from_state {j first s}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (start : Stable (snapshot first)) (reach : Reach Round.program first s)
    (visible : w ≠ Rule.View.past) (showing : Display snap w xs)
    (mode : ModuleLL snap.now) (agree : side snap w = s.now) : Recorded s.now xs := by
  have layout := (Invariant.reachable_layout init reach).1.1
  have safe := protected_path init start reach
  obtain ⟨_,dx,d⟩ := layout "死亡" _ rfl
  obtain ⟨_,cx,c⟩ := layout "沟通" _ rfl
  obtain ⟨_,rfl,okd⟩ := typed_many d
  obtain ⟨_,rfl,okc⟩ := typed_many c
  obtain ⟨ds,rfl⟩ := key_rows okd
  obtain ⟨cs,rfl⟩ := key_rows okc
  rw [← agree]
  refine recorded visible showing mode (ds:=ds) (cs:=cs) (by rw [agree]; exact dx)
    (by rw [agree]; exact cx) ?_ ?_
  · intro m
    have h := List.all_eq_true.mp (show (ds.map (V.key "卡")).all (checks (fun _ => true)) = true by
      simpa only [checks_many] using safe _ (by decide) _ dx) _ (List.mem_map_of_mem m)
    contradiction
  · intro m
    have h := List.all_eq_true.mp (show (cs.map (V.key "卡")).all (checks (fun _ => true)) = true by
      simpa only [checks_many] using safe _ (by decide) _ cx) _ (List.mem_map_of_mem m)
    contradiction

end Joint.ModuleSupport.Markers
