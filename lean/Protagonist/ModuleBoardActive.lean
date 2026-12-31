import Protagonist.ModuleBoardTotals

/-! G10 生者实际位置完整表。读取真实 loc 和 G5 生者，不读取事件虚位。
    实际位置稍后用于 LL.R2，虚位只传给 G10 命中判定。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 23000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State} {cap i : Nat}

theorem coord_rows {xs : List V} (typed : Elements xs locT) :
    ∃ ys : List Death.Coord, xs = ys.map coord := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨_,_,rfl,l,r⟩ := typed_pair (typed x List.mem_cons_self)
    obtain ⟨a,rfl⟩ := typed_key l
    obtain ⟨z,rfl⟩ := typed_key r
    obtain ⟨ys,rfl⟩ := ih (fun x m => typed _ (List.mem_cons_of_mem _ m))
    exact ⟨(a,z)::ys,rfl⟩

theorem Board.at_coords (b : Board s g d r p snap) (lib : Library) (env : Row) :
    ∃ ys, eval lib snap env (f "loc") = .ok (coords ys) ∧
      ∀ a z, (a,z) ∈ ys ↔ p.places.lookup a = some z := by
  obtain ⟨_,read,typed⟩ := b.full "loc" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many typed
  obtain ⟨ys,rfl⟩ := coord_rows all
  refine ⟨ys,field_now (b.loc.trans read),?_⟩
  intro a z
  rw [b.sites.places,Plot.ShownAt,b.shown,Invariant.items,read]
  simp [List.mem_map,coord,cardV,areaV]

def ActualLocations (p : Panel) (xs : List Death.Coord) : Prop :=
  ∀ a z, (a,z) ∈ xs ↔ a ∈ p.living ∧ p.zone a = z

theorem Board.actual (b : Board s g d t.now p snap) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (link : Ledger.LiveLink lib) (env : Row) :
    ∃ xs, eval lib snap env Death.living = .ok (coords xs) ∧ ActualLocations p xs := by
  obtain ⟨ys,read,atLoc⟩ := b.at_coords lib env
  let inPlay : Death.Coord → Bool := fun y => p.living.contains y.1
  refine ⟨ys.filter inPlay,?_,?_⟩
  · unfold Death.living
    refine Origin.keep_eval (by decide) read ?_ (by intros;rfl)
    intro y m vs
    let ctx := ("死亡在场",coord y)::("累计." ++ "死亡在场",V.many .seq locT vs)::env
    obtain ⟨zs,active,perm⟩ := b.people init reach link ctx
    have arg : eval lib snap ctx (v "死亡在场").first = .ok (.key "卡" y.1) := by
      rw [E.first,v,eval.eq_4,eval.eq_2];rfl
    change eval lib snap ctx _ = _
    rw [E.has,eval_at_bin _ active arg]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp [inPlay,perm.mem_iff]
  · intro a z
    simp only [List.mem_filter,inPlay,List.contains_iff_mem,atLoc]
    constructor
    · rintro ⟨hit,mem⟩
      exact ⟨mem,by rw [Panel.zone,hit];rfl⟩
    · rintro ⟨mem,rfl⟩
      refine ⟨?_,mem⟩
      obtain ⟨⟨name,whereAt⟩,inside,eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
      change name = a at eq
      subst name
      cases pos : p.places.lookup a with
      | none => exact False.elim (bne_iff_ne.mp (List.lookup_eq_none_iff.mp pos _ inside) rfl)
      | some z => rw [Panel.zone,pos];rfl

end Joint.ModuleSupport.Real
