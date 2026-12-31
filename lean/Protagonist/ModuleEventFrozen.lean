import Protagonist.ModuleEventProtect

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 每个真正经过 311 的位点都用原始执行栈构造防护输入和联合结果，
    不假设临时展示恰等于实位。 -/
open Rule.Death Rule.Friendly.Evidence
variable {p : Panel} {b : FrozenInput}

theorem request_list {vs} (typed : Elements vs Death.requestTy) :
    ∃ xs : List (Nat × V), vs = xs.map rowOf := by
  induction vs with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    obtain ⟨_,w,rfl,n,_⟩ := typed_pair (typed v List.mem_cons_self)
    obtain ⟨i,rfl⟩ := typed_nat n
    obtain ⟨xs,rfl⟩ := ih (fun y mem => typed _ (List.mem_cons_of_mem _ mem))
    exact ⟨(i,w)::xs,rfl⟩

theorem occurs_once {a : String} {xs : List String} (nd : xs.Nodup) (mem : a ∈ xs) :
    xs.count a = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|m
    · simp [List.count_cons,List.count_eq_zero_of_not_mem fresh]
    · simp [List.count_cons,show x ≠ a by rintro rfl; contradiction,ih tail m]

structure Defenses (r : Seed) (g : Input) (d : Digits) (p : Panel) (b : FrozenInput) : Prop where
  exact : ActualLocations p b.places
  single : (b.places.map Prod.fst).Nodup
  immune : ∀ x ∈ p.living, b.immune.contains (cardV x) = immuneAt r g d p x
  guards : ∀ x ∈ p.living, b.guards.count (cardV x) = p.count x "护"

theorem Defenses.count (h : Defenses r g d p b) (mem : a ∈ p.living) :
    (b.places.map Prod.fst).count a = 1 :=
  occurs_once h.single (List.mem_map.mpr ⟨(a,p.zone a),(h.exact _ _).mpr ⟨mem,rfl⟩,rfl⟩)

def requestBag (xs : List (Nat × V)) := V.many .bag requestTy (xs.map rowOf)

theorem protect_input (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest) (env : Row) :
    ∃ b, Defenses r g d (Delta.Received s a) b ∧
      t.now.lookup "deathRequests" = some (requestBag b.requests) ∧
      eval afterRequest (Source.view (snapshot t)) env Death.protection = .ok b.protection := by
  let p := Delta.Received s a
  let snap := Source.view (snapshot t)
  have reach := Reach.extend before.prev before.actual.raw
  have board := origin_board before dec init seat (snapshot t) (fun _ _ => rfl)
  have mode : snap.now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (t:=scopeT) (by rfl) _).trans (configured dec init reach (k:="m") (by decide))
  obtain ⟨xs,people,perm⟩ := board.people init before.prev people_link env
  obtain ⟨places,real,located⟩ := board.actual init before.prev people_link env
  have single := unique_people board init before.prev real
  obtain ⟨guards,imm⟩ := measured board dec init before.prev mode people perm
  have full := (Invariant.reachable_layout init.1 reach).1.1
  obtain ⟨_,requests,typed⟩ := full "deathRequests" _ rfl
  obtain ⟨_,rfl,ty⟩ := typed_many typed
  obtain ⟨ds,rfl⟩ := request_list ty
  obtain ⟨_,prot,typed⟩ := full "protection" _ rfl
  obtain ⟨ps,rfl,_⟩ := typed_many typed
  obtain ⟨_,sol,typed⟩ := full "soldier" _ rfl
  obtain ⟨soldier,rfl⟩ := typed_bit typed
  have hp : snap.now.lookup "protection" = some (.many .seq cardT ps) :=
    (visible_lookup (t:=seqT cardT) (by rfl) _).trans prot
  have hs : snap.now.lookup "soldier" = some (.b soldier) :=
    (visible_lookup (t:=.bit) (by rfl) _).trans sol
  let data : FrozenInput :=
    ⟨places,guardBag p xs,reordered .set ps,immortals r g d p xs,soldier,ds⟩
  refine ⟨data,⟨located,single,fun _ m => immortal_iff perm m,?_⟩,requests,?_⟩
  · intro x m
    have nd : xs.Nodup := perm.symm.nodup (List.Pairwise.filter _ board.sites.placeKeys)
    simp only [data,bag_count,occurs_once nd (perm.symm.subset m),Nat.one_mul,p]
  · exact eval_at_bin .pair real (eval_at_bin .pair (eval_at_un (.cast .set) (field_now hp))
      (eval_at_bin .pair imm (eval_at_bin .pair guards (field_now hs))))

theorem submitted (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest)
    (h : FromStep t n l ms env mid raw old post wire) (pt : n.node.point = 311) :
    ∃ b ps amount out, Defenses r g d (Delta.Received s a) b ∧
      t.now.lookup "deathRequests" = some (requestBag b.requests) ∧
      Adjacent b ps ∧ Verdict b ps amount out ∧ mid.now.lookup "frozenDeath" = some out ∧
      eval Round.program.library (Source.view (snapshot t)) env (Casting.expr "G3.冻结死亡") = .ok out := by
  obtain ⟨_,run,saved⟩ := h.pre_read (submit_cases h.node pt).1.1.2
  obtain ⟨_,_,body⟩ := extracted Position.Dead.freeze_link run
  obtain ⟨rs,arg,more⟩ := extracted freeze_links.1 body
  obtain ⟨_,pair,result⟩ := extracted freeze_links.2 more
  obtain ⟨b,aligned,req,prot⟩ := protect_input dec init seat before [("全请求",rs)]
  have requests : (Source.view (snapshot t)).now.lookup "deathRequests" = some (requestBag b.requests) :=
    (visible_lookup (t:=Death.bagTy) (by decide +kernel) _).trans req
  rw [field_now requests] at arg;cases arg
  obtain ⟨_,_,got,read,rfl⟩ := Agree.pair_run pair
  rw [v,eval.eq_2] at read; cases read
  cases Except.ok.inj (got.symm.trans prot)
  obtain ⟨ps,n,co,ok⟩ := full_batch (b:=b) result
  exact ⟨b,ps,n,_,aligned,req,co,ok,saved,run⟩

end Joint.ModuleSupport.Origin.Track
