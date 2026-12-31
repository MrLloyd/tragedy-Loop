import Protagonist.ModuleEventAreaBatch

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

/-! 用每条原请求的出现数判断每个活卡的区域因子，与 311 的实扣及替死同源。 -/
open Rule.Space Rule.Death Delta
variable {p : Panel} {item : Item} {z : String} {vs ws : List V} {u₁ u₂ : Nat}
    {xs ov : List Death.Coord}

variable {e : Section} {key actor note : String} {j : Nat} {x : V}
variable {row : Read} {v : Joint.View}

theorem real_hits (k : String) (xs : List (Nat × V)) :
    directs k (xs.map rowOf) = hits (.just (cardV k)) xs := by
  rw [directs,List.map_map];rfl

theorem Quota.matches {m : Nat} (h : Quota r g d p item z m vs)
    (bound : m ≤ item.names.length) (positive : vs ≠ [])
    (area : item.area? = some z) (live : k ∈ p.living)
    (pos : row.prior.zone k = p.zone k)
    (paid : debitMatches row k (immuneAt r g d row.prior k) (directs k vs) = true) :
    areaRead (exactScope r g d) row item k (deathFace r g d row.prior k) = true := by
  have nonzero := (h.nonempty positive).1
  have limit := h.limit k live
  let virtual := item.names.contains k && (k == "仙人" || deathFace r g d row.prior k == "双胞胎")
  have can (shift : CanShift r g d item k) : virtual = true := by
    rcases shift with ⟨member,same|twins⟩
    · subst k; simp [virtual,member]
    · simp [virtual,member,twins]
  let imm := immuneAt r g d row.prior k
  rw [areaRead,area]
  change (((row.prior.zone k == z || virtual) &&
    (debitMatches row k imm 1 || item.actor == "临时工" && debitMatches row k imm 2)) ||
    ((!(row.prior.zone k == z) || virtual) && debitMatches row k imm 0)) = true
  rw [pos,Bool.or_eq_true]
  by_cases zero : directs k vs = 0
  · right
    rw [zero] at paid
    refine Bool.and_eq_true_iff.mpr ⟨?_,paid⟩
    by_cases shift : CanShift r g d item k
    · simp [can shift]
    have diff : p.zone k ≠ z := by
      intro yes
      rw [h.fixed _ live shift,if_pos yes] at zero
      omega
    simp [diff]
  · left
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · by_cases shift : CanShift r g d item k
      · simp [can shift]
      have same : p.zone k = z := by
        apply Classical.byContradiction
        intro diff
        rw [h.fixed _ live shift,if_neg diff] at zero
        contradiction
      simp [same]
    · rw [Bool.or_eq_true]
      simp only [Item.names] at bound
      by_cases one : directs k vs = 1
      · left;rw [one] at paid;exact paid
      right
      split at bound
      · rename_i temp
        change m ≤ 2 at bound
        rw [show directs k vs = 2 by omega] at paid
        exact Bool.and_eq_true_iff.mpr ⟨temp,paid⟩
      · change m ≤ 1 at bound
        omega

theorem area_batch (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (hit : InBatch e row) :
    Origins.BatchOK (exactScope r g d) row ⟨key,actor⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := Incident.rewind init dec reach mem hit.1
  obtain ⟨s,u,n,l,ms,prev,act,pre,afterP,pt,frame⟩ := paid311 init dec reach mem hit
  refine ⟨?_,real_affected dec init seat prev act pt pre afterP⟩
  split
  case isFalse => trivial
  rename_i area
  obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp area
  obtain ⟨w,_,_,_,_,_,before,f⟩ := frame.before311 init dec act pt
  obtain ⟨moves,m,ys,bound,read,h⟩ := real_area dec init loaded seat before f line eq
  have nonempty : ys ≠ [] := by
    intro nil;subst ys
    exact batch_not_empty dec init seat before act pt pre afterP hit read
  obtain ⟨b,ps,amount,safe,bs,settle⟩ := settled_batch dec init seat before act pt
  rw [requestBag,read] at bs
  cases bs
  have aligned := before.aligned dec init seat moves
  intro k live
  have here : k ∈ (Received s v.seat).living := pre ▸ live
  have there : k ∈ (Received w v.seat).living := by
    rw [panel_active,← (aligned _).1];exact (panel_active _ _).mp here
  have named := ((before.board dec init seat).sites.listed dec init before.prev).active there
  rw [Origins.at_slot (Real.cast dec init) named]
  apply h.matches bound nonempty eq there (by rw [pre];exact (aligned _).2)
  rw [real_hits]
  rw [←pre,←afterP] at settle
  exact aligned_debit safe settle live there (by rw [pre];exact aligned)
    (by rw [pre];exact before.same_immune dec init seat there here)
    (by rw [pre];exact before.totals dec init seat _ _)

end Joint.ModuleSupport.Origin.Track
