import Protagonist.ModuleSites
import Protagonist.ModuleFaceRead
import Protagonist.ModuleOrigins

/-! 原地址的角色格只显示制作名单中的实体。临时工？只在制作中确有
    临时工时出现，绝不据疑问名称自行生成身份槽。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine SlotRelation CastStage Joint.Plot Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {root t : State} {a : String} {p : Panel}

theorem on_list (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (a : String) :
    V.key "卡" a ∈ Invariant.names t.now ↔ a ∈ g.names := by
  rw [Invariant.names,Invariant.items,configured dec init reach (k:="roster") (by decide)]
  change V.key "卡" a ∈ (d.ns.map (card g (d.given g))).map Invariant.key ↔ _
  constructor
  · intro h
    obtain ⟨v,m,eq⟩ := List.mem_map.mp h
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    change V.key "卡" x = V.key "卡" a at eq
    cases eq
    exact (CastWire.reordered dec).subset mem
  · intro h
    exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (f:=card g (d.given g))
      ((CastWire.reordered dec).symm.subset h),rfl⟩

theorem original_host (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (a : String) :
    V.key "卡" a ∈ Invariant.entities t.now ↔ Real.host a ∈ g.names := by
  unfold Invariant.entities Real.host
  by_cases tmp : a = "临时工？"
  · subst a
    have hidden := (Real.cast dec init).hidden
    split <;> simp_all only [on_list dec init reach,beq_self_eq_true,↓reduceIte,
      List.mem_cons,true_or,iff_self]
  · split <;> simp [tmp,on_list dec init reach]

def ListedPanel (g : Input) (p : Panel) :=
  (∀ a ∈ p.places.map Prod.fst, Real.host a ∈ g.names) ∧
  (∀ a ∈ p.dead, Real.host a ∈ g.names)

theorem Sites.listed (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (read : Sites t.now p) : ListedPanel g p := by
  have pos := Position.reachable_position init.1 reach
  have inside (a : String) (h : V.key "卡" a ∈ Invariant.located t.now) :=
    (original_host dec init reach a).mp (pos.inScope _ h).1
  constructor
  · intro b m
    obtain ⟨⟨a,z⟩,mem,rfl⟩ := List.mem_map.mp m
    cases look : p.places.lookup a with
    | none => exact False.elim (bne_iff_ne.mp (List.lookup_eq_none_iff.mp look _ mem) rfl)
    | some z => exact inside _ (displayed_key init.1 reach ((read.places _ _).mp look))
  · intro a m
    exact inside _ (pos.gone _ ((read.dead a).mp m))

theorem ListedPanel.active (listed : ListedPanel g p) (mem : a ∈ p.living) :
    Real.host a ∈ g.names :=
  listed.1 _ (List.mem_filter.mp mem).1

theorem as_name (mem : Real.host a ∈ g.names) : a ∈ g.names ∨ a = "临时工？" := by
  by_cases h : a = "临时工？"
  · exact Or.inr h
  · exact Or.inl (by simpa [Real.host,h] using mem)

theorem ListedPanel.present (dec : Decoded s g cap i d) (listed : ListedPanel g p) :
    let x := exactScope s g d
    Origins.Present x (x.names ++ p.living ++ p.dead) ∧
    Origins.Present x (p.places.map Prod.fst) := by
  dsimp only
  simp only [Origins.present_iff]
  exact ⟨⟨⟨fun _ mem => occupied dec (.inl mem),fun _ mem => occupied dec
    (as_name (listed.active mem))⟩, fun _ mem => occupied dec (as_name (listed.2 _ mem))⟩,
    fun _ mem => occupied dec (as_name (listed.1 _ mem))⟩

end Joint.ModuleSupport.Delta
