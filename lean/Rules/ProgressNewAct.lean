import Rules.ProgressCharge

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def receipts (s : State) :=
  (List.range (daysN s + 1)).flatMap fun day =>
    ["5","9"].flatMap fun tag => stampList (issuers s.now) (.n day) (.key "文本" tag)

def actLeft (s : State) :=
  (unspent (receipts s) (Invariant.items s.now "actDone")).length

theorem same_receipts {s t l} (edge : step Round.program s l = .ok t) :
    receipts t = receipts s := by
  simp only [receipts,(limit_fixed edge).2,issuers_unchanged edge]

theorem Leg.same_receipts {s t} (path : Leg s t) : receipts t = receipts s := by
  induction path with
  | halt => rfl
  | step _ edge _ ih => exact ih.trans (Rule.Progress.same_receipts (reviewStep_iff.mp edge).1)

def priceKeys := ["loc","roster","y","x","day","phase","actDone"]

theorem current_price {s : State} {n : Node} (m : n ∈ Round.program.nodes) :
    ∀ k ∈ priceKeys, (view n.point s).now.lookup k = s.now.lookup k := by
  rw [any_view m]
  have vis : priceKeys.all (fun k => (grant Round.program.schema 0 .now k).isSome) = true := by decide +kernel
  intro k hit
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp vis k hit)
  exact window h

def Within (s : State) := ∀ a ∈ Invariant.located s.now, a ∈ Invariant.entities s.now

theorem charge_in {s n stamp}
    (m : n ∈ Round.program.nodes) (cap : dayN s ≤ daysN s)
    (full : Complete Round.program.schema (snapshot s))
    (name : ∃ k ∈ ["5","9"], s.now.lookup "phase" = some (.key "文本" k))
    (proof : NewAct (view n.point s) (issuers (view n.point s).now) stamp) :
    stamp ∈ receipts s ∧ stamp ∉ Invariant.items s.now "actDone" := by
  obtain ⟨d,p,day,phase,mem,unused⟩ := proof
  have read := current_price (s := s) m
  obtain ⟨k,state,observed⟩ := name
  have dy : s.now.lookup "day" = some (.n (dayN s)) :=
    read_nat (pt := 0) full (by decide +kernel)
  rw [read _ (by decide),dy] at day
  rw [read _ (by decide),observed] at phase
  cases day
  cases phase
  have same : issuers (view n.point s).now = issuers s.now := by
    simp only [issuers,Invariant.entities,Invariant.names,Invariant.items,
      read "roster" (by decide),read "y" (by decide),read "x" (by decide)]
  rw [same] at mem
  rw [Invariant.items,read _ (by decide)] at unused
  exact ⟨List.mem_flatMap.mpr ⟨dayN s,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨k,state,mem⟩⟩,unused⟩

theorem new_act {c first s t k l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (safe : Within s)
    (pc : s.pc = pcAt k) (keys : k ∈ ["五任意","九任意"])
    (edge : step Round.program s l = .ok t) (dest : t.pc = pcAt "任意提交") :
    ∃ stamp, t.now.lookup "pendingAct" = some stamp ∧ stamp ∈ receipts s ∧
      stamp ∉ Invariant.items s.now "actDone" := by
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨n,mem,stamp,_,_,_,locked,rows,item⟩ := charged verified full pc keys edge dest
  have read := current_price (s := s) mem
  have subset : ∀ a ∈ Invariant.located (view n.point s).now, a ∈ Invariant.entities (view n.point s).now := by
    simpa only [Within,Invariant.located,Invariant.entities,Invariant.names,Invariant.items,
      read "loc" (by decide),read "roster" (by decide)] using safe
  obtain ⟨_,_,_,eq,new⟩ := powers_finite subset rows item
  cases eq
  refine ⟨stamp,locked,charge_in mem (reachable_clock verified init reach).2.2.1 full ?_ new⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl
  · exact ⟨"5",by decide,at_five verified init reach pc⟩
  · exact ⟨"9",by decide,at_nine verified init reach pc⟩

end Rule.Progress
