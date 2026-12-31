import Protagonist.ModuleBoardPeople

/-! G5 遍历位置表时保留原顺序。交付盘格按消息重放，故只能断言
    生者排列相等。后续规则按成员、基数和总和消去此差异。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State}

theorem Board.located (b : Board s g d r p snap) (lib : Library) (env : Row) :
    eval lib snap env (fieldsOf "取所在" (f "loc") cardT) = .ok (.many .seq cardT (Invariant.located r)) := by
  obtain ⟨_,get,ty⟩ := b.full "loc" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many ty
  rw [Invariant.located,Invariant.items,get,fieldsOf,collect,Ledger.ids_map]
  apply flat_rows (encode:=id) (xs:=xs) (a:=locT)
      (by rw [List.map_id];exact field_now (b.loc.trans get))
  intro x hx prev
  obtain ⟨v,w,rfl,t,_⟩ := typed_pair (all x hx)
  obtain ⟨_,rfl⟩ := typed_key t
  refine ⟨cardT,?_⟩
  simp only [id,E.one,E.first,Casting.v,eval.eq_4,eval.eq_2]; rfl

theorem Board.people (b : Board s g d t.now p snap) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t)
    (link : Ledger.LiveLink lib) (env : Row) :
    ∃ ys : List String, eval lib snap env live = .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧
      ys.Perm p.living := by
  have typed : Elements (Invariant.located t.now) cardT := by
    obtain ⟨_,get,ty⟩ := b.full "loc" _ rfl
    obtain ⟨xs,rfl,all⟩ := typed_many ty
    rw [Invariant.located,Invariant.items,get]
    intro x m
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,rfl,t,_⟩ := typed_pair (all _ mem)
    exact t
  obtain ⟨zs,keys⟩ := key_rows typed
  have nd : zs.Nodup := no_dupes (V.key "卡") (by
    rw [← keys];exact (Position.reachable_position init.1 reach).single)
  have pairs : zs.Perm (p.places.map Prod.fst) := by
    apply permuted nd b.sites.placeKeys
    intro x
    have key : x ∈ zs ↔ V.key "卡" x ∈ Invariant.located t.now := by rw [keys]; simp
    rw [key]
    constructor
    · intro m
      obtain ⟨z,h⟩ := key_displayed init.1 reach m
      obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp ((b.sites.places _ _).mpr h)
      rw [eq]
      exact List.mem_map.mpr ⟨(x,z),by simp,rfl⟩
    · intro m
      obtain ⟨⟨a,z⟩,mem,rfl⟩ := List.mem_map.mp m
      cases look : p.places.lookup a with
      | none => exact False.elim (bne_iff_ne.mp (List.lookup_eq_none_iff.mp look _ mem) rfl)
      | some z => exact displayed_key init.1 reach ((b.sites.places _ _).mp look)
  refine ⟨zs.filter p.live,?_,pairs.filter _⟩
  rw [Deal.live,unit_call link,liveExpr]
  have src := b.located (after lib "G5.生者") [("_单位",.b true)]
  rw [keys] at src
  apply Origin.keep_eval (by decide) src _ (by intros; rfl)
  intro a _ vs
  exact b.live_at (by decide) (a:=a) (by rw [v,eval.eq_2];rfl)

end Joint.ModuleSupport.Real
