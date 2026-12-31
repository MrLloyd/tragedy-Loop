import Protagonist.ModuleRoundInputs

/-! 正式条件按人物量化，同一候选的当轮重装面与旧盘门槛不能分离。 -/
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
variable {b : Panel} {w : Row}

open Origins
variable {due : Bool}

def whoDealt (z : Seed) (g : Input) (d : Digits) (e : Section) (x : String) :=
  (exactScope z g d).dealt e.start.post x (slot g d x)

def worthy (z : Seed) (g : Input) (d : Digits) (e : Section) (x : String) :=
  let old := e.start.prior
  (whoDealt z g d e x == "因果残片" && old.live x && 2 ≤ old.friendly x) ||
  (whoDealt z g d e x == "叙述者" && 3 ≤ old.meter)

def lost (z : Seed) (g : Input) (d : Digits) (e : Section) (x : String) :=
  whoDealt z g d e x == "因果残片" && e.start.prior.dead.contains x

def selectedHope (z : Seed) (g : Input) (d : Digits) (e : Section) :=
  1 < e.start.post.cycle && e.start.post.living.any (worthy z g d e)

def selectedLoss (z : Seed) (g : Input) (d : Digits) (e : Section) :=
  1 < e.start.post.cycle && e.start.post.living.any (lost z g d e)

theorem GrantView.slot_read (h : GrantView z g d e snap due) {x : String}
    (mem : x ∈ e.start.post.living) (k : String) :
    ((exactScope z g d).slot x
       (fun r => (exactScope z g d).dealt e.start.post x r == k)).holds "0" =
    (whoDealt z g d e x == k) := by
  obtain ⟨_,board⟩ := h.current
  simp only [Scope.slot,board.cast.read (h.names.active mem),Option.any_some,whoDealt]

theorem GrantView.hope (h : GrantView z g d e snap due) :
    Selected (hope (exactScope z g d) e) ↔ selectedHope z g d e = true := by
  rw [selectedHope,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  unfold Origins.hope
  constructor
  · rintro ⟨t,m,pass⟩
    rcases List.mem_append.mp m with high|story
    · obtain ⟨x,known,rfl⟩ := List.mem_map.mp high
      obtain ⟨here,test⟩ := List.mem_filter.mp known
      rw [h.slot_read here] at pass
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      exact ⟨test.1,x,here,by simp [worthy,pass,test.2.1,test.2.2]⟩
    split at story
    · rename_i test
      obtain ⟨x,here,rfl⟩ := List.mem_map.mp story
      rw [h.slot_read here] at pass
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      exact ⟨test.1,x,here,by simp [worthy,pass,test.2]⟩
    · contradiction
  · rintro ⟨earlier,x,here,test⟩
    simp only [worthy,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
    rcases test with ⟨⟨pass,live⟩,threshold⟩|⟨pass,threshold⟩
    · exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨here,by simp [earlier,live,threshold]⟩)),(h.slot_read here _).trans pass⟩
    · refine ⟨_,List.mem_append_right _ ?_,(h.slot_read here _).trans pass⟩
      rw [if_pos (by simp [earlier,threshold])]
      exact List.mem_map_of_mem here

theorem GrantView.despair (h : GrantView z g d e snap due) :
    Selected (despair (exactScope z g d) e) ↔ selectedLoss z g d e = true := by
  rw [selectedLoss,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨t,m,pass⟩
    obtain ⟨x,known,rfl⟩ := List.mem_map.mp m
    obtain ⟨here,test⟩ := List.mem_filter.mp known
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨test.1,x,here,Bool.and_eq_true_iff.mpr ⟨(h.slot_read here _).symm ▸ pass,test.2⟩⟩
  · rintro ⟨earlier,x,here,test⟩
    obtain ⟨pass,dead⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨here,Bool.and_eq_true_iff.mpr ⟨decide_eq_true earlier,dead⟩⟩),
      (h.slot_read here _).trans pass⟩


def person := Casting.v "现卡"
def fragment := isRole person "因果残片"
def positiveOld :=
  let high := every [fragment,liveAt (f "prevLoc") (f "prevDead") person,
    le (.n 2) (prevF person)]
  let story := both (isRole person "叙述者") (le (.n 3) (Casting.get (f "prevMeter") (.n 0)))
  either high story
def negativeOld := both fragment ((f "prevDead").has person)
def priorMatch (test : E) := both (f "hasPrev") (anyOf "现卡" live test)

theorem GrantView.occupation (h : GrantView z g d e snap due) {a : String}
    (m : a ∈ e.start.post.living) (arg : eval lib snap env person = .ok (.key "卡" a)) (k) :
    eval lib snap env (isRole person k) = .ok (.b (whoDealt z g d e a == k)) := by
  obtain ⟨_,board⟩ := h.current
  have mem := h.names.active m
  have valid := h.valid a mem
  have tag : eval lib snap env (role k) = .ok (.key "身份" k) := by rw [role,E.key,eval.eq_1];rfl
  rw [isRole,E.eq,eval_at_bin _ (board.dealt mem valid (by decide) (by decide) (by decide) arg) tag]
  simp only [Binary.apply,key_test,whoDealt]

theorem GrantView.criterion (h : GrantView z g d e snap due) (link : Ledger.LiveLink lib)
    (body : E) (pred : String → Bool)
    (test : ∀ r, Before r e.start.prior snap → ∀ a ∈ e.start.post.living, ∀ ctx,
      eval lib snap ctx person = .ok (.key "卡" a) → eval lib snap ctx body = .ok (.b (pred a))) :
    eval lib snap env (priorMatch body) =
      .ok (.b (1 < e.start.post.cycle && e.start.post.living.any pred)) := by
  rw [priorMatch,both,eval_cond (field_now h.old.flag)]
  by_cases old : 1 < e.start.post.cycle
  · obtain ⟨r,prior⟩ := h.old.later old
    obtain ⟨xs,src,perm⟩ := h.live lib link env
    have eq : e.start.post.living.any pred = xs.any pred := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,perm.mem_iff]
    simp only [decide_eq_true old,if_true,Bool.true_and,eq]
    apply role_any (by decide) src
    intro a mem
    exact test r prior a (perm.subset mem) _ (by rw [person,Casting.v,eval.eq_2];rfl)
  · simp only [decide_eq_false old,Bool.false_eq_true,if_false,Bool.false_and,E.b,eval.eq_1]
    rfl

theorem GrantView.positive (h : GrantView z g d e snap due) (link : Ledger.LiveLink lib) :
    eval lib snap env (priorMatch positiveOld) = .ok (.b (selectedHope z g d e)) := by
  apply h.criterion link positiveOld (worthy z g d e)
  intro r old a m ctx arg
  have valid := h.valid _ (h.names.active m)
  have friend := old.friendly valid (by
    intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide +kernel) (by decide) arg
  have ready := enough friend 2
  have who := h.occupation m arg "因果残片"
  have living := old.live_at (by decide) arg
  have story := and_eval (h.occupation m arg "叙述者") (enough (old.gauge lib ctx) 3)
  have run := or_eval (and_eval who (and_eval living (and_eval ready true_eval))) story
  simpa only [positiveOld,fragment,every,List.foldr_cons,List.foldr_nil,Bool.and_true,
    Bool.and_assoc,worthy] using run

theorem GrantView.negative (h : GrantView z g d e snap due) (link : Ledger.LiveLink lib) :
    eval lib snap env (priorMatch negativeOld) = .ok (.b (selectedLoss z g d e)) := by
  apply h.criterion link negativeOld (lost z g d e)
  intro r old a m ctx arg
  exact and_eval (h.occupation m arg "因果残片") (old.dead_mem arg)

end Joint.ModuleSupport.Delta.StartRound
