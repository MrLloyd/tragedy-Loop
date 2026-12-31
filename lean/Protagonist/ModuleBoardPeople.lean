import Protagonist.ModuleEvaluate

/-! G5 生者表与盘面 living 按同一人物双向对应，允许字段次序不同。
    远方和移除沿用正式 liveAt，死亡者始终不计入生者。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}

theorem no_dupes {α β : Type} (f : α → β) {xs : List α} (nd : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun m => fresh (List.mem_map_of_mem m),ih tail⟩

theorem permuted {xs ys : List String} (nx : xs.Nodup) (ny : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  have once (x : String) {ls : List String} (nd : ls.Nodup) :
      ls.count x = if x ∈ ls then 1 else 0 := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      rw [List.nodup_cons] at nd
      by_cases e : a = x
      · subst a; simp [List.count_cons,List.count_eq_zero_of_not_mem nd.1]
      · simp [List.count_cons,e,Ne.symm e,ih nd.2]
  exact List.perm_iff_count.mpr fun x => by rw [once x nx,once x ny];simp [same]

theorem Board.region {k : String} (b : Board s g d r p snap)
    (dist : ("命中." ++ k == k) = false)
    (free : Ledger.independent k x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Deal.lookup k (f "loc") x (area "候场")) = .ok (.key "区域" (p.zone a)) := by
  obtain ⟨_,get,ty⟩ := b.full "loc" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many ty
  obtain ⟨ys,rfl,known⟩ := pairs all
  have showAt (z) : p.places.lookup a = some z ↔ (V.key "卡" a,V.key "区域" z) ∈ ys := by
    rw [b.sites.places,Plot.ShownAt,b.shown,Invariant.items,get]
    simp only [List.mem_map,encodeRow,V.pair.injEq]
    constructor
    · rintro ⟨⟨x,y⟩,m,rfl,rfl⟩
      exact m
    · exact fun m => ⟨_,m,rfl,rfl⟩
  have deflt : eval lib snap env (area "候场") = .ok (.key "区域" "候场") := by rw [area,E.key,eval.eq_1];rfl
  apply lookup_selected (field_now (b.loc.trans get)) deflt free arg dist
  · cases pos : p.places.lookup a with
    | some z => left;rw [Panel.zone,pos];exact (showAt _).mp pos
    | none => right;rw [Panel.zone,pos];rfl
  · intro y m
    obtain ⟨n,z,eq⟩ := known _ m
    have found := (Prod.mk.inj eq).2
    subst y
    rw [Panel.zone,(showAt z).mpr m]
    rfl

theorem Board.live_at (b : Board s g d r p snap)
    (free : Ledger.independent "查所在" x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (liveAt (f "loc") (f "dead") x) = .ok (.b (p.live a)) := by
  obtain ⟨_,get,ty⟩ := b.full "dead" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  have dead : eval lib snap env ((f "dead").has x) = .ok (.b (p.dead.contains a)) := by
    rw [E.has,Death.eval_at_bin _ (field_now (b.dead.trans get)) arg]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem,b.sites.dead,Invariant.items,get]
  have zones : eval lib snap env (klist "区域" ("远方"::boardNames)) =
      .ok (.many .seq areaT (("远方"::boardNames).map (V.key "区域"))) := by
    rw [klist,eval.eq_1];rfl
  apply and_eval (Death.eval_at_un .not dead)
  have here := b.region (k := "查所在") (by decide) free arg
  rw [E.has,Death.eval_at_bin _ zones here]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp [Make.boards,boardNames]

end Joint.ModuleSupport.Real
