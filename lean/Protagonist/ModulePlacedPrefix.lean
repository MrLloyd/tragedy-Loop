import Protagonist.ModulePlacedRule
import Protagonist.ModulePlacedKeyFace
import Protagonist.ModuleTagPoint

/-! 同一席的密钥观察严格截止于本步之前。排除越过后续整步的误读，也排除把本步
    其它消息按不同索引拼入前缀。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage
set_option maxRecDepth 23000
set_option maxHeartbeats 1900000

variable {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {root s u t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {r : Read} {v : Joint.View} {c : Context}

def isKey (r : Read) := r.kind = "揭示" ∧ r.msg.2[1]? = some "密钥"

def announcedAt (xs : List Read) (loop day : Nat) : Prop :=
  ∃ r ∈ xs, isKey r ∧ r.prior.cycle = loop ∧ r.prior.day + 1 = day

theorem index_range {p i xs} (mem : r ∈ records p i xs) :
    i ≤ r.index ∧ r.index < i + xs.length := by
  obtain ⟨pre,y,tail,rfl,rfl⟩ := (records_iff _ _ _ _).mp mem
  simp only [List.length_append,List.length_cons];omega

theorem records_before (post : Reach program u t) (a : String) {r : Read}
    (h : r.index < (visible u a).length) :
    r ∈ records {} 0 (visible t a) ↔ r ∈ records {} 0 (visible u a) := by
  have initialRows : ∃ xs, visible t a = visible u a ++ xs := by
    induction post with
    | initial => exact ⟨[],by simp⟩
    | extend _ edge ih =>
      obtain ⟨xs,old⟩ := ih
      obtain ⟨ys,new⟩ := Joint.visible_step a edge
      exact ⟨xs ++ ys,by rw [←new,old,List.append_assoc]⟩
  obtain ⟨suffix,eq⟩ := initialRows
  rw [eq,records_append,List.mem_append,Nat.zero_add]
  exact or_iff_left (fun m => Nat.not_le_of_lt h (index_range m).1)

theorem no_key_placement {j} (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (norm : normalize program s = .ok (some n))
    (lab : l ∈ n.labels) (ran : execute program s n l = .ok u)
    (sent : EffectSupport.published s n l.values = .ok ms)
    (pc : s.pc = pcAt "后手放置") (mem : r ∈ slice s a ms) : r.kind ≠ "揭示" := by
  obtain ⟨env,g,out,e⟩ := transit_norm init prev norm lab ran
  have key := same_pc (e.pc.symm.trans pc)
  have m : n.node ∈ Progress.rows n.node.key := List.mem_filter.mpr ⟨e.mem,by simp⟩
  rw [key] at m
  change n.node ∈ [placeAt "后手放置" "放置0" "3" (Rule.Deal.seat "J")] at m
  obtain ⟨_,_,_,_,_,_,h⟩ := Origin.from_step init prev norm lab sent
  intro label
  have active : Action.relevant r.msg = true := by
    unfold Read.kind at label
    rw [Action.relevant,label];rfl
  have possible := (Tagged.receipt init prev h mem active).1
  rw [List.mem_singleton.mp m,label] at possible
  exact (by decide : Tagged.allowed 20 "揭示" ≠ true) possible

theorem prior_keys {j} (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (post : Reach program u t)
    (norm : normalize program s = .ok (some n)) (lab : l ∈ n.labels)
    (ran : execute program s n l = .ok u) (sent : EffectSupport.published s n l.values = .ok ms)
    (pc : s.pc = pcAt "后手放置") (mem : r ∈ slice s a ms) {y : Read} (label : y.kind = "揭示") :
    (y ∈ (records {} 0 (visible t a)).filter relevant ∧ y.index < r.index) ↔
      y ∈ records {} 0 (visible s a) := by
  obtain ⟨m,h,delta⟩ := record_delta ran a
  rw [sent] at h;cases h
  have prior := (index_range mem).1
  constructor
  · rintro ⟨yes,earlier⟩
    have atEnd : r ∈ records {} 0 (visible u a) := delta.symm ▸ List.mem_append_right _ mem
    have lt := (index_range atEnd).2
    simp only [Nat.zero_add] at lt
    have hit := (records_before post a (Nat.lt_trans earlier lt)).mp (List.mem_filter.mp yes).1
    rw [delta,List.mem_append] at hit
    exact hit.resolve_right (fun bad => no_key_placement init prev norm lab ran sent pc bad label)
  · intro hit
    have lt := (index_range hit).2
    simp only [Nat.zero_add] at lt
    have atEnd : y ∈ records {} 0 (visible u a) := delta.symm ▸ List.mem_append_left _ hit
    have left := (index_range atEnd).2
    simp only [Nat.zero_add] at left
    refine ⟨List.mem_filter.mpr ⟨(records_before post a left).mpr atEnd,?_⟩,Nat.lt_of_lt_of_le lt prior⟩
    unfold relevant
    rw [label];rfl

def MatchingKeys (root : State) (a : String) : Prop :=
  ∀ ⦃s : State⦄, Reach program root s → s.pc = pcAt "后手放置" →
    (V.n (dayN s) ∈ Invariant.items s.now "keyDays" ↔
     loopN s ≤ 2 ∧ announcedAt (records {} 0 (visible s a)) (loopN s) (dayN s))

theorem synchronized_keys (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (other : q.header.m ≠ "FS")
    (keys : v.seat ∈ who → MatchingKeys root v.seat)
    (shapes : ∀ x ∈ (observed t q v).notifications, isKey x → ∃ a, x.msg = ("揭示",[a,"密钥"]))
    (identity : ∀ x ∈ (observed t q v).notifications,
      Origins.IdentityOK (observed t q v) (exactScope z g d) d x) :
    KeysAt z.m root t v.seat (observed t q v) := by
  intro s u n l ms r prev post norm lab ran sent mem pc auth _ _ seen
  have raw : (observed t q v).notifications = (records {} 0 (visible t v.seat)).filter relevant := by
    simp [observed,other,extract]
  have time := received_time init.1 (start_log init) prev auth (intact_origin dec init)
  have cy : loopN s = r.prior.cycle := by rw [seen.before,loopN,Invariant.nat,time.1]
  have day : dayN s = r.prior.day := by rw [seen.before,dayN,Invariant.nat,time.2.1]
  change _ ↔ V.n (dayN s) ∈ _
  rw [keys auth prev pc,cy,day]
  simp only [dueDay,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨⟨_,small⟩,x,hit,⟨⟨⟨⟨earlier,reveal⟩,key⟩,same⟩,dated⟩⟩
    rw [raw] at hit
    exact ⟨small,x,(prior_keys init.1 prev post norm lab ran sent pc mem reveal).mp
      ⟨hit,earlier⟩,⟨reveal,key⟩,same,dated⟩
  · rintro ⟨small,x,old,⟨reveal,key⟩,same,dated⟩
    obtain ⟨hit,earlier⟩ := (prior_keys init.1 prev post norm lab ran sent pc mem reveal).mpr old
    rw [←raw] at hit
    obtain ⟨a,eq⟩ := shapes _ hit ⟨reveal,key⟩
    have ll := (Real.cast dec init).message_key loaded (identity _ hit) eq
    exact ⟨⟨ll,small⟩,x,hit,⟨⟨⟨⟨earlier,reveal⟩,key⟩,same⟩,dated⟩⟩

end Joint.ModuleSupport.Delta
