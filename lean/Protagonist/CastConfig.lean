import Protagonist.CastOwners
import Protagonist.PlotGift

/-! 直接联系真实制作的固定字段、F2 来源写法和整史上的 FS 选择。 -/
namespace Joint.CastStage
open Rule Machine SlotRelation
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {root t : State}

theorem configured (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) {k} (mem : k ∈ Casting.layout.map Prod.fst) :
    t.now.lookup k = (CastWire.expected s g d).lookup k := by
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨_,legal,_⟩ := SlotBridge.bindOK.mp begin
  rw [Invariant.config_at_reach init.1 legal reach mem,
    CastWire.decoded_row dec ((Casting.legal_iff _ _).mp legal).1]

def selectedFS (p : Structure) := p.y ∈ ["FS.R1","FS.R2","FS.R3"] ∧
  ∀ x ∈ p.x, x ∈ ["FS.R4","FS.R5","FS.R6"]

theorem checked_selection {p} (ok : fsStructure p = true) : selectedFS p := by
  obtain ⟨y,x⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact ⟨List.contains_iff_mem.mp y,fun a h => List.contains_iff_mem.mp (List.all_eq_true.mp x a h)⟩

theorem fs_config (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (fs : s.m = "FS") (sel : selectedFS g.p) :
    Plot.FSCore t.now ∧
      (V.key "规则" "FS.R6" ∈ ((Progress.view 0 t).now.lookup "y").toList ++
        Invariant.items (Progress.view 0 t).now "x" → g.p.x.contains "FS.R6" = true) := by
  have stable := @configured _ _ _ _ _ _ _ _ dec init reach
  have y : t.now.lookup "y" = some (.key "规则" g.p.y) := stable (k := "y") (by decide)
  have x : t.now.lookup "x" = some (.many .seq Casting.ruleT (g.p.x.map (V.key "规则"))) :=
    stable (k := "x") (by decide)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a h
    rw [Invariant.items,x,y,Option.toList_some] at h
    change a ∈ V.key "规则" g.p.y :: g.p.x.map (V.key "规则") at h
    rcases List.mem_cons.mp h with eq|other
    · exact ⟨_,List.mem_append_left ["FS.R4","FS.R5","FS.R6"] sel.1,eq⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp other
    exact ⟨z,List.mem_append_right ["FS.R1","FS.R2","FS.R3"] (sel.2 _ hz),rfl⟩
  · rw [stable (k := "m") (by decide),← fs]
    rfl
  · intro h
    rw [Progress.view,Invariant.items,restrict,
        Space.Safety.visible_lookup (t := Casting.ruleT) (by rfl),
        Space.Safety.visible_lookup (t := Casting.seqT Casting.ruleT) (by rfl)] at h
    change V.key "规则" "FS.R6" ∈ (t.now.lookup "y").toList ++ Invariant.items t.now "x" at h
    rw [Invariant.items,x,y,Option.toList_some] at h
    rcases List.mem_cons.mp h with eq|other
    · have bad := sel.1
      rw [← (V.key.inj eq).2] at bad
      contradiction
    obtain ⟨z,h,eq⟩ := List.mem_map.mp other
    exact List.contains_iff_mem.mpr ((V.key.inj eq).2 ▸ h)

def facesOnly (r : Slot) := (r.front,r.back)

theorem writing_face {stock : List Slot} {a b : Slot} {j}
    (pos : (Make.writing stock a).get j = some b) : facesOnly b = facesOnly a := by
  simp only [Make.writing] at pos
  split at pos
  · simp only [Family.interleave,Family.weave,Family.ofList,Family.map] at pos
    split at pos
    · contradiction
    simp only [Bind.bind,Option.bind_eq_some] at pos
    obtain ⟨f,idx,res⟩ := pos
    have mem := List.mem_of_getElem? idx
    split at res
    · rcases List.mem_cons.mp mem with rfl|tail
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp res
        rfl
      · rw [List.mem_singleton.mp tail] at res
        have e := List.mem_singleton.mp (List.mem_of_getElem? res)
        rw [e]
        rfl
    · contradiction
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp pos
    rfl

theorem labels_face {stock xs ys : List Slot} {j} (pos : (Make.labels stock xs).get j = some ys) :
    ys.map facesOnly = xs.map facesOnly := by
  induction xs generalizing j ys with
  | nil =>
    rw [List.mem_singleton.mp (List.mem_of_getElem? pos)]
  | cons a xs ih =>
    rw [Make.labels,List.map_cons,Family.seq] at pos
    obtain ⟨⟨x,ys⟩,here,rfl⟩ := Option.map_eq_some'.mp pos
    obtain ⟨one,tail,_⟩ := product_at here
    simp only [List.map_cons,writing_face one,ih tail]

def faceOf (u : String × Slot) := (u.1,facesOnly u.2)

theorem named_face (ns : List String) {xs ys : List Slot}
    (eq : xs.map facesOnly = ys.map facesOnly) :
    (ns.zip xs).map faceOf = (ns.zip ys).map faceOf := by
  induction ns generalizing xs ys with
  | nil => simp
  | cons a ns ih =>
    cases xs <;> cases ys <;> simp only [List.map_nil,List.map_cons,List.cons.injEq] at eq <;>
      try contradiction
    · rfl
    simp only [List.zip_cons_cons,List.map_cons,List.cons.injEq]
    exact ⟨congrArg (Prod.mk a) eq.1,ih eq.2⟩

theorem actual_roles (dec : Decoded s g cap i d) :
    ((d.given g).map faceOf).Perm ((assignment g d).map faceOf) := by
  have eq := named_face (g.sorted.map Prod.fst) (labels_face dec.2.2.1)
  rw [Digits.given,assignment,List.map_append,List.map_append,named,named,eq]
  exact List.perm_append_comm

end Joint.CastStage
