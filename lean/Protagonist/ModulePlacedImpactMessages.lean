import Protagonist.ModulePlacedImpactRows

/-! 311 的公告序列恰好来自冻结组合的各项，另发主死与跟随均不含揭示。 -/
namespace Joint.ModuleSupport.Delta.KeyImpact
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence Rule.Source Rule.Agree Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

variable {xs : List Item}

def follow := Event.one (Deal.msg History.people "跟随" Flow.x.second)
def Body (snap : Snapshot) (env : Row) (raw : V) :=
  eval program.library snap env Event.commitMessages = .ok raw ∨
    eval program.library snap env (Event.commitMessages.cat follow) = .ok raw

theorem from_notices {y z}
    (held : Stored snap.now xs)
    (ran : eval program.library snap env Event.commitMessages = .ok raw)
    (hit : Has (V.pair y (.pair (.key "文本" "揭示") z)) raw) :
    ∃ p ∈ exposed xs, posted p = V.pair y (.pair (.key "文本" "揭示") z) := by
  change eval program.library snap env (notices.cat (expr "G3.主死公告")) = _ at ran
  rcases Agree.from_cat ran hit with ⟨_,read,msg⟩|⟨_,read,msg⟩
  · rw [all_announcements held] at read;cases read
    obtain ⟨_,_,_,eq,item⟩ := msg
    cases eq
    exact exposed_of item
  · have good := Tagged.library_clean (point := 108) (k := "G3.主死公告") (by decide +kernel) read
    exact False.elim ((by decide : Tagged.allowed 108 "揭示" ≠ true) (good _ msg _ _ rfl _ _ rfl))

theorem from_body {y z} (held : Stored snap.now xs)
    (run : Body snap env raw) (hit : Has (V.pair y (.pair (.key "文本" "揭示") z)) raw) :
    ∃ p ∈ exposed xs, posted p = V.pair y (.pair (.key "文本" "揭示") z) := by
  rcases run with ran|ran
  · exact from_notices held ran hit
  rcases Agree.from_cat ran hit with ⟨_,read,msg⟩|⟨_,read,msg⟩
  · exact from_notices held read msg
  · have ok : Tagged.clean 0 (fun _ => false) false none follow = true := by decide +kernel
    have good := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
      (Tagged.none_acc env) ok read
    exact False.elim ((by decide : Tagged.allowed 0 "揭示" ≠ true) (good _ msg _ _ rfl _ _ rfl))

theorem disclosed {m}
    (held : Stored snap.now xs)
    (run : Body snap env raw) (dec : messages raw = .ok old)
    (mem : m ∈ old) (kind : m.kind = "揭示") :
    ∃ p ∈ exposed xs, m = notice p := by
  obtain ⟨y,z,hit,audience,args⟩ := Tagged.message dec mem
  rw [kind] at hit
  obtain ⟨p,here,eq⟩ := from_body held run hit
  simp only [posted,KeyDeath.posted,V.pair.injEq,true_and] at eq
  rcases eq with ⟨rfl,rfl⟩
  have access : m.audience = who := (Except.ok.inj audience).symm
  have names : m.args = [p.1,p.2] := (Except.ok.inj args).symm
  refine ⟨p,here,?_⟩
  cases m;unfold notice KeyDeath.notice;simp_all only [Message.mk.injEq,true_and]

theorem has_post {p}
    (held : Stored snap.now xs) (run : Body snap env raw) (member : p ∈ exposed xs) :
    Has (posted p) raw := by
  have base {u} (ran : eval program.library snap env Event.commitMessages = .ok u) :
      Has (posted p) u := by
    change eval program.library snap env (notices.cat (expr "G3.主死公告")) = _ at ran
    apply cat_left ran
    intro z read
    rw [all_announcements held] at read;cases read
    exact ⟨_,_,_,rfl,posted_mem member⟩
  rcases run with ran|ran
  · exact base ran
  exact cat_left ran fun _ e => base e

theorem key_of_body (auth : a ∈ who)
    (held : Stored snap.now xs)
    (run : Body snap env raw) (dec : messages raw = .ok old) :
    rawKey a old ↔ ∃ p ∈ exposed xs, p.2 = "密钥" := by
  constructor
  · rintro ⟨m,mem,_,kind,k⟩
    obtain ⟨p,here,rfl⟩ := disclosed held run dec mem kind
    exact ⟨p,here,Option.some.inj k⟩
  · rintro ⟨p,member,key⟩
    exact ⟨_,KeyDeath.posted_present (p := (p.1,p.2,false,false)) dec (has_post held run member),
      auth,rfl,congrArg some key⟩

def dates := (lt (f "day") (f "days")).cond
  ((f "keyDays").cat (Event.freshExposure Dusk.tomorrow)) (f "keyDays")

def checkedNode (n : Node) :=
  n.point != 311 || (Rule.Source.prior n "eventBatch" &&
    Agree.containsWrite n.effect.patch "keyDays" dates &&
    (sameE n.effect.messages Event.commitMessages || sameE n.effect.messages (Event.commitMessages.cat follow)))

theorem checked : program.nodes.all checkedNode := by decide +kernel

theorem body_of (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 311) :
    Body (Rule.Source.view mid) env raw ∧ Rule.Source.prior n.node "eventBatch" = true ∧
      ("keyDays",dates) ∈ n.node.effect.patch := by
  have good := List.all_eq_true.mp checked _ h.node
  simp only [checkedNode,point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at good
  refine ⟨?_,good.1.1,Agree.containsWrite_mem good.1.2⟩
  have read := h.read
  rw [Rule.Source.actual_view h.node] at read
  rcases good.2 with opt|opt <;> rw [sameE_eq opt] at read
  · exact .inl read
  · exact .inr read

theorem frozen_notice (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 311)
    {m} (mem : m ∈ old) (kind : m.kind = "揭示") :
    ∃ p, Frozen s p ∧ m = notice p := by
  obtain ⟨xs,st⟩ := stored init prev full
  obtain ⟨b,prior,_⟩ := body_of h point
  obtain ⟨p,inside,eq⟩ := disclosed (moved h prior st) b h.decoded mem kind
  exact ⟨p,frozen_at st inside,eq⟩

end Joint.ModuleSupport.Delta.KeyImpact
