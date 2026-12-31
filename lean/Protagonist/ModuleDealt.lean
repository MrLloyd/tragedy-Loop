import Protagonist.ModuleFaceLookup

/-! 从正式读姿推出复原后的表里。附着只影响 MZ.R1，内面取决于当时槽值。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Death Delta
variable {p : Panel} {r : Row} {lib : Library} {env : Row}

theorem gauge_read (full : Rule.Space.Safety.Covers Round.program.schema r)
    (same : snap.now.lookup "meter" = r.lookup "meter") (synced : Supplies r p) :
    eval lib snap env inner = .ok (.b (p.meter % 2 == 1)) := by
  obtain ⟨_,read,typed⟩ := full "meter" _ rfl
  rw [synced.meter,gauge,read]
  rcases typed_opt typed with rfl|⟨_,rfl,t⟩
  · simp [inner,E.eq,E.n,Casting.get,f,eval,readAt,same,read,need,Bind.bind,
      Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure]
  · obtain ⟨n,rfl⟩ := typed_nat t
    simp [inner,E.eq,E.n,Casting.get,f,eval,readAt,same,read,need,Bind.bind,
      Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure]
    apply Bool.eq_iff_iff.mpr
    simp

theorem host_read (full : Rule.Space.Safety.Covers Round.program.schema r)
    (same : snap.now.lookup "attached" = r.lookup "attached") (synced : Supplies r p)
    (valid : a ∈ characterNames) :
    ∃ xs, snap.now.lookup "attached" = some (.many .seq placeT xs) ∧
      xs.contains (.key "位置" a) = (p.attached.lookup a).isSome := by
  obtain ⟨_,read,typed⟩ := full "attached" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  refine ⟨xs,same.trans read,?_⟩
  have ne : a ≠ "库存" := fun h => (by decide : "库存" ∉ characterNames) (h ▸ valid)
  have exactCount := synced.attached a
  rw [hosts,if_neg ne,Invariant.items,read] at exactCount
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,← List.count_pos_iff,← exactCount]
  cases val : p.attached.lookup a with
  | none => simp
  | some n =>
    have inList : (a,n) ∈ p.attached := by
      obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp val
      simp [eq]
    exact iff_of_true (synced.positive.2.positive _ inList) rfl

structure Table (s : Seed) (g : Input) (d : Digits) (r : Row) (p : Panel) (snap : Snapshot) : Prop where
  cast : Cast s g d
  roles : Restored s g d snap.now
  full : Rule.Space.Safety.Covers Round.program.schema r
  sync : Supplies r p
  attached : snap.now.lookup "attached" = r.lookup "attached"
  meter : snap.now.lookup "meter" = r.lookup "meter"
  main : snap.now.lookup "y" = some (.key "规则" g.p.y)

theorem Table.dealt {x : E} (tbl : Table s g d r p snap) (mem : host a ∈ g.names)
    (valid : a ∈ characterNames) (free : Ledger.independent "查表里" x)
    (clear : SameBatch.avoids "表里" x) (inside : Ledger.independent "卡注入" x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (dealRole x) =
      .ok (.key "身份" ((exactScope s g d).dealt p a (slot g d a))) := by
  let bound : Row := ("表里",field s g d a)::env
  have ext : eval lib snap bound x = .ok (.key "卡" a) :=
    (SameBatch.omission lib snap _ _ _ x clear []).trans arg
  have place := Ledger.card_value inside ext valid
  obtain ⟨xs,read,hosts⟩ := host_read tbl.full tbl.attached tbl.sync valid
  have forced : eval lib snap bound
      (both ((f "y").eq (rule "MZ.R1")) ((f "attached").has (fromCard x))) =
      .ok (.b (g.p.y == "MZ.R1" && (p.attached.lookup a).isSome)) := by
    have main : eval lib snap bound ((f "y").eq (rule "MZ.R1")) =
        .ok (.b (g.p.y == "MZ.R1")) := by
      simp [E.eq,rule,E.key,eval,f,readAt,tbl.main,need,Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp
    rw [both,eval_cond main]
    split
    · rename_i yes
      rw [E.has,eval_at_bin _ (field_now read) place]
      simp only [Binary.apply,hosts,yes,Bool.true_and]
    · rename_i no
      simp [no,E.b,eval,Pure.pure,Except.pure]
  have gval := @gauge_read snap p r lib bound tbl.full tbl.meter tbl.sync
  rw [dealRole,eval_at_bind (role_lookup tbl.cast tbl.roles mem free arg),eval_cond forced,
    eval_cond gval,Scope.dealt]
  have plan : (exactScope s g d).plan = g.p := rfl
  rw [plan]
  split
  · rw [role,E.key,eval.eq_1];rfl
  · split
    · cases e : ((exactScope s g d).face a (slot g d a)).back <;>
        simp [bound,Casting.get,field,v,E.first,E.second,eval,need,List.lookup_cons,pair,e,
          Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure]
    · simp [bound,field,v,E.first,eval,need,List.lookup_cons,pair,Bind.bind,Except.bind,Unary.apply]

def roleKeys := ["roleMap","attached","meter","y"]

theorem table_at (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) {j : String}
    (pc : t.pc = pcAt j) (later : j ∉ beforeReset) {seat : String} (auth : seat ∈ who)
    (read : ∀ k ∈ roleKeys, snap.now.lookup k = t.now.lookup k) :
    Table s g d t.now (Received t seat) snap := by
  refine ⟨cast dec init,?_,(Invariant.reachable_layout init.1 reach).1.1,
    Supplies.reachable init.1 reach auth (intact_origin dec init),read _ (by decide),
    read _ (by decide),?_⟩
  · rw [Restored,read "roleMap" (by decide)]
    exact restored dec init reach pc later
  · rw [read "y" (by decide)]
    exact configured dec init reach (k := "y") (by decide)

theorem listed (dec : Decoded s g cap i d)
    (init : Start q (d.json s g) root) (mem : host a ∈ g.names) : a ∈ characterNames := by
  by_cases temp : a = "临时工？"
  · subst a;decide
  rw [host,if_neg (by simp [temp])] at mem
  have present : V.key "卡" a ∈ Invariant.names root.now := by
    rw [Invariant.names,Invariant.items,configured dec init .initial (k := "roster") (by decide)]
    exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (f := card g (d.given g))
      ((CastWire.reordered dec).symm.subset mem),rfl⟩
  obtain ⟨b,m,eq⟩ := (Ledger.reachable_roster init.1 .initial).listed (.key "卡" a) (by
    unfold Invariant.entities
    split <;> simp [present])
  exact (V.key.inj eq).2.symm ▸ m

end Joint.ModuleSupport.Real
