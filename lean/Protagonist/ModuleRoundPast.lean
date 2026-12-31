import Protagonist.ModuleRoundSnapshot
import Protagonist.ModuleBoardStock

/-! 复原后按上轮快照读生死、位置、友好及槽值。点筹按最后一笔，
    正式实物的键唯一性使它与公开计数相等。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Rule.Death Real

structure Before (r : Row) (p : Panel) (snap : Snapshot) : Prop where
  full : Rule.Space.Safety.Covers program.schema r
  stock : Ledger.Ready r
  sync : Supplies r p
  sites : Sites r p
  shown : Plot.shown r = Invariant.items r "loc"
  loc : snap.now.lookup "prevLoc" = r.lookup "loc"
  dead : snap.now.lookup "prevDead" = r.lookup "dead"
  meter : snap.now.lookup "prevMeter" = r.lookup "meter"
  funds : snap.now.lookup "prevTokens" = r.lookup "tokens"

variable {p : Panel} {r : Row} {x : E}

theorem past_funds (h : Ledger.Ready r) (matchTokens : snap.now.lookup "prevTokens" = r.lookup "tokens")
    (sync : Supplies r p) {x k : E} {kind : String} (valid : a ∈ characterNames)
    (free : Ledger.independent "上轮筹" ((fromCard x).pair k))
    (inside : Ledger.independent "卡注入" x) (arg : eval lib snap env x = .ok (.key "卡" a))
    (tok : eval lib snap env k = .ok (.key "种类" kind)) :
    eval lib snap env (Deal.lookup "上轮筹" (f "prevTokens") ((fromCard x).pair k) (.n 0)) = .ok (.n (p.count a kind)) := by
  obtain ⟨vals,lk,good⟩ := h
  have data : eval lib snap env (f "prevTokens") = .ok (.many .seq countT ((Real.amounts vals).map encodeRow)) := by
    rw [Real.amounts,List.map_map]
    exact field_now (matchTokens.trans lk)
  have needle : eval lib snap env ((fromCard x).pair k) = .ok (Ledger.code (a,kind)) :=
    eval_at_bin .pair (Ledger.card_value inside arg valid) tok
  rw [sync.count _ _ _ lk]
  have zero : eval lib snap env (.n 0) = .ok (.n 0) := by rw [E.n,eval.eq_1];rfl
  apply lookup_selected data zero free needle (by decide)
  · by_cases occurs : (a,kind) ∈ vals.map Prod.fst
    · obtain ⟨⟨b,n⟩,mem,eq⟩ := List.mem_map.mp occurs
      change b = _ at eq
      subst b
      rw [measure_of_mem good.single mem]
      exact .inl (List.mem_map.mpr ⟨_,mem,rfl⟩)
    · exact .inr (by rw [Ledger.absent occurs])
  · intro value found
    obtain ⟨⟨b,n⟩,mem,eq⟩ := List.mem_map.mp found
    have same : b = (a,kind) := Ledger.encoded.mp (Prod.mk.inj eq).1
    subst b
    rw [measure_of_mem good.single mem]
    exact (Prod.mk.inj eq).2.symm


theorem Before.region {k : String} (b : Before r p snap)
    (dist : ("命中." ++ k == k) = false)
    (free : Ledger.independent k x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Deal.lookup k (f "prevLoc") x (area "候场")) = .ok (.key "区域" (p.zone a)) := by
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

theorem Before.live_at (b : Before r p snap)
    (free : Ledger.independent "查所在" x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (liveAt (f "prevLoc") (f "prevDead") x) = .ok (.b (p.live a)) := by
  obtain ⟨_,get,ty⟩ := b.full "dead" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  have dead : eval lib snap env ((f "prevDead").has x) = .ok (.b (p.dead.contains a)) := by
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


theorem Before.gauge (b : Before r p snap) (lib : Library) (env : Row) :
    eval lib snap env (Casting.get (f "prevMeter") (.n 0)) = .ok (.n p.meter) := by
  obtain ⟨_,read,typed⟩ := b.full "meter" _ rfl
  rw [b.sync.meter,Delta.gauge,read]
  rcases typed_opt typed with rfl|⟨_,rfl,t⟩
  · rw [Casting.get,eval.eq_5,field_now (b.meter.trans read),E.n,eval.eq_1];rfl
  · obtain ⟨n,rfl⟩ := typed_nat t
    rw [Casting.get,eval.eq_5,field_now (b.meter.trans read),E.n,eval.eq_1];rfl



theorem Before.friendly (b : Before r p snap) (valid : a ∈ characterNames)
    (free : ∀ k ∈ ["友","希"], Ledger.independent "上轮筹" ((fromCard x).pair (token k)))
    (allowed : Ledger.independent "卡注入" x) (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (prevF x) = .ok (.n (p.friendly a)) := by
  have tok (k : String) : eval lib snap env (token k) = .ok (.key "种类" k) := by
    rw [token,E.key,eval.eq_1];rfl
  exact eval_at_bin .add
    (past_funds b.stock b.funds b.sync valid (free "友" (by decide)) allowed arg (tok _))
    (past_funds b.stock b.funds b.sync valid (free "希" (by decide)) allowed arg (tok _))

theorem Before.dead_mem (b : Before r p snap) (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env ((f "prevDead").has x) = .ok (.b (p.dead.contains a)) := by
  obtain ⟨_,get,ty⟩ := b.full "dead" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  rw [E.has,eval_at_bin _ (field_now (b.dead.trans get)) arg]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,b.sites.dead,Invariant.items,get]

structure Prev (b : Panel) (c : Nat) (snap : Snapshot) : Prop where
  flag : snap.now.lookup "hasPrev" = some (.b (decide (1 < c)))
  first : c = 1 → snap.now.lookup "prevDead" = some (.many .seq cardT [])
  later : 1 < c → ∃ r, Before r b snap

theorem previous (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (prev : Reach program root s) (pc : s.pc = pcAt "复原")
    (seat : a ∈ who) (eq : ∀ k ∈ history, snap.now.lookup k = s.now.lookup k) :
    Prev (Received s a) (loopN s) snap := by
  rcases prior_state init prev pc (by decide) with ⟨no,empty,one⟩|⟨old,gt⟩
  · rw [one]
    exact ⟨(eq _ (by decide)).trans no,fun _ => (eq _ (by decide)).trans empty,by simp⟩
  have blank := (Plot.settled_reach Invariant.installed_verify init prev).2.resolve_right
    (by rw [Plot.atSome_iff pc];decide)
  refine ⟨by rw [eq _ (by decide),old.flag,decide_eq_true gt],by omega,?_⟩
  exact fun _ => ⟨s.now,(Invariant.reachable_layout init prev).1.1,Ledger.reachable_stock init prev,
    Supplies.reachable init prev seat safe, Sites.reachable init prev seat safe,
    by simp [Plot.shown,Invariant.items,blank],(eq _ (by decide)).trans old.loc,
    (eq _ (by decide)).trans old.dead,(eq _ (by decide)).trans old.meter,
    (eq _ (by decide)).trans old.tokens⟩

end Joint.ModuleSupport.Delta.StartRound
