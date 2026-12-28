import Protagonist.Protocol
import Protagonist.Canonical
import Protagonist.Soundness
import Rules.Reachability
import Rules.Installed

/-! 基准直接量化 Json.parse、正式初始化和原始可达，而非某个有限测试空间。 -/
namespace Joint
open Lean Rule Machine

def Start (q : Query) (j : Json) (s : State) : Prop :=
  Flow.beginGame Round.program Round.extra j = .ok s ∧ q.agrees j s = true

def Original (q : Query) (k : String) : Prop :=
  ∃ w j s t, Json.parse w = .ok j ∧ Start q j s ∧ Reach Round.program s t ∧
    exactView q.target t = true ∧ gameKey j = k

theorem start_iff {j q s} : begin? q j = .ok (some s) ↔ Start q j s := by
  have init : ∀ t, Flow.beginGame Round.program Round.extra j = .ok t →
      (Casting.parse j).isOk = true := by
    intro t h
    unfold Flow.beginGame at h
    cases eq : Casting.parse j with
    | error _ => simp [eq,Bind.bind,Except.bind] at h
    | ok _ => rfl
  cases e : Flow.beginGame Round.program Round.extra j with
  | error why =>
    cases hp : (Casting.parse j).isOk <;>
      simp [Start,begin?,hp,e,Bind.bind,Except.bind,Pure.pure,Except.pure]
  | ok t =>
    cases agree : q.agrees j t <;>
      simp [Start,begin?,init t e,e,agree,Bind.bind,Except.bind,Pure.pure,Except.pure]
    all_goals first | (rintro ⟨rfl,h⟩; contradiction) | (intro he; cases he; assumption)

theorem firstHit_total {xs : List α} {f : α → Report}
    (ok : ∀ x ∈ xs, (f x).failed = false) : (firstHit f xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [firstHit]
    have h := ok a (by simp)
    have k := ih fun x hx => ok x (by simp [hx])
    split <;> simp [h,k]

theorem total {c s} (reach : GameReach c s) (opts h d) : (search opts h s d).failed = false := by
  induction d generalizing s with
  | zero => rw [search]; split <;> try rfl
            split <;> rfl
  | succ d ih =>
    rw [search]
    split
    · rfl
    split
    · rfl
    cases win : outcome s with
    | some winners =>
      have hn : normalize Round.program s = .ok none := by
        unfold outcome at win
        split at win <;> simp_all [normalize]
      rw [hn]
    | none =>
      obtain ⟨labels,en,_,exactLabels⟩ := (reachable_modes c s reach win).1
      obtain ⟨l,t,stepOk⟩ := reachable_progress c s reach win
      obtain ⟨n,hn,_,_⟩ := edge_iff.mp stepOk
      have eq : labels = n.labels := by
        simp [enabled,hn,Except.map] at en
        exact en.symm
      rw [hn]
      apply firstHit_total
      intro x hx
      have hl := choicesWith_subset ((Space.mem_uniq ..).mp hx)
      obtain ⟨u,eu⟩ := (exactLabels x).mp (eq.symm ▸ hl)
      obtain ⟨m,hm,_,run⟩ := edge_iff.mp eu
      rw [hn] at hm
      cases hm
      obtain ⟨root,init,path⟩ := reach
      simp only [edge,run,explored]
      exact ih ⟨root,init,.extend path eu⟩

def Placed (q : Query) := ∀ ⦃j s⦄, Start q j s → PlacementLaw q.target s

theorem page_sound {q f a hit} (r : checkPage q f a = .ok (some hit)) :
    f.describes hit.candidate ∧
    ∃ root, Start q hit.candidate root ∧ Witness q.target root hit.state (q.budget a.cap) := by
  unfold checkPage at r
  cases hx : f.get a.page with
  | none => by_cases h : a.page ≥ f.size <;> simp [h,hx,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
  | some c =>
    by_cases h : a.page ≥ f.size
    · simp [h,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
    let d := q.budget a.cap
    cases start : begin? q c with
    | error _ => simp [h,hx,inspectCandidate,start,throw,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
    | ok opt =>
      cases opt with
      | none => simp [h,hx,inspectCandidate,start,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
      | some s =>
        have init := start_iff.mp start
        have succ := total (c:=c) (s:=s) ⟨s,init.1,.initial⟩ {} q.target d
        cases hs : (search {} q.target s d).hit with
        | none => simp [h,hx,inspectCandidate,start,← show d = q.budget a.cap from rfl,hs,succ,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
        | some t =>
          simp [h,hx,inspectCandidate,start,← show d = q.budget a.cap from rfl,hs,succ,pure,Except.pure, Bind.bind,Except.bind,SeqRight.seqRight] at r <;> try contradiction
          cases r
          exact ⟨(f.exact c).mpr ⟨a.page,Nat.lt_of_not_ge h,hx⟩,s,init,search_sound hs⟩

theorem page_complete {q : Query} {f : Family Json} {a : Address} {c s t}
    (raw : Start q c s) (law : PlacementLaw q.target s)
    (w : Witness q.target s t (q.budget a.cap))
    (inside : a.page < f.size) (atPage : f.get a.page = some c) :
    ∃ u, checkPage q f a = .ok (some ⟨c,u⟩) := by
  have valid : GameReach c s := ⟨s,raw.1,.initial⟩
  have success := total valid {} q.target (q.budget a.cap)
  have hit := search_complete (opts := {}) law .initial w
  obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨u,by simp [checkPage, Nat.not_le.mpr inside, atPage, inspectCandidate,
    start_iff.mpr raw,success,e,Bind.bind,Except.bind,SeqRight.seqRight,pure,Except.pure]⟩

def Structural (p : Plan) (r : Nat) (c : Json) : Prop :=
  ∃ roster ∈ Make.delayed p.seed, ∃ plan ∈ p.plans,
    (Make.branch p.seed roster plan r p.allowed true).describes c

/-- 分层审查前提。它们不引用搜索结果、工作量、命中率或任何旧程序。
    见 docs/inverse/joint-proof.md、joint-casting.md、joint-stages.md。 -/
structure Interpretation (p : Plan) : Prop where
  encodable : ∀ ⦃r c⦄, Structural p r c → ∃ w, Json.parse w = .ok c
  placed : Placed p.q
  production : ∀ ⦃c s t ls⦄, (∃ w, Json.parse w = .ok c) → Start p.q c s → replay Round.program s ls = .ok t →
    exactView p.q.target t = true → ∃ bound, ∀ r ≥ bound, Structural p r (eraseText c)
  privateText : ∀ ⦃c s t ls⦄, (∃ w, Json.parse w = .ok c) → Start p.q c s → replay Round.program s ls = .ok t →
    exactView p.q.target t = true → gameKey (eraseText c) = gameKey c ∧
    ∃ s' t', Start p.q (eraseText c) s' ∧ replay Round.program s' ls = .ok t' ∧
      exactView p.q.target t' = true

def Published (p : Plan) (k : String) : Prop :=
  ∃ i hit, checkPage p.q (p.family (diagonal i).cap) (diagonal i) = .ok (some hit) ∧
    gameKey hit.candidate = k

theorem every_page {p : Plan} {a hit}
    (enc : ∀ ⦃r c⦄, Structural p r c → ∃ w, Json.parse w = .ok c)
    (r : checkPage p.q (p.family a.cap) a = .ok (some hit)) :
    Original p.q (gameKey hit.candidate) := by
  obtain ⟨mem,s,start,ls,_,path,e⟩ := page_sound r
  obtain ⟨w,encoded⟩ := enc ((assemble_exact ..).mp mem)
  exact ⟨w,hit.candidate,s,hit.state,encoded,start,replay_reach path,e,rfl⟩

theorem union_iff (p : Plan) (rules : Interpretation p) (k : String) :
    Published p k ↔ Original p.q k := by
  constructor
  · rintro ⟨_,hit,r,rfl⟩
    exact every_page rules.encodable r
  · rintro ⟨w,j,s,t,parsed,start,path,observed,rfl⟩
    obtain ⟨ls,replayed⟩ := reach_replay path
    obtain ⟨b,all⟩ := rules.production ⟨w,parsed⟩ start replayed observed
    obtain ⟨same,u,v,init,edges,final⟩ := rules.privateText ⟨w,parsed⟩ start replayed observed
    let r := b + ls.length
    have model : (p.family r).describes (eraseText j) :=
      (assemble_exact ..).mpr (all r (by dsimp [r]; omega))
    obtain ⟨index,le,atPage⟩ := ((p.family r).exact _).mp model
    let a := Address.mk r index
    have len : ls.length ≤ p.q.budget a.cap := by unfold Query.budget; dsimp [a,r]; omega
    obtain ⟨z,ok⟩ := page_complete (a:=a) init (rules.placed init) ⟨ls,len,edges,final⟩ le atPage
    exact ⟨tri (a.cap+a.page)+a.page,⟨eraseText j,z⟩,by rw [fair]; exact ok,same⟩

/-- 已核实旧状态的优先续算，沿用原制作与初见，不需要旧目标的否定结论。 -/
def Anchored (q : Query) (h : Hit) : Prop :=
  (∃ w, Json.parse w = .ok h.candidate) ∧
  ∃ root, Start q h.candidate root ∧ Reach Round.program root h.state

theorem extend_sound {q prior hit} (a : Anchored q prior)
    (ok : extendHit q prior = .ok (some hit)) :
    Anchored q hit ∧ Original q (gameKey hit.candidate) := by
  obtain ⟨⟨w,hj⟩,s,init,path⟩ := a
  have noerr := total (c:=prior.candidate) (s:=prior.state) ⟨s,init.1,path⟩ {} q.target (q.budget 0)
  cases found : (search {} q.target prior.state (q.budget 0)).hit with
  | none => simp [extendHit,noerr,found,Bind.bind,Except.bind,SeqRight.seqRight,pure,Except.pure] at ok
  | some v =>
    simp [extendHit,noerr,found,Bind.bind,Except.bind,SeqRight.seqRight,pure,Except.pure] at ok
    cases ok
    obtain ⟨ls,_,r,e⟩ := search_sound found
    obtain ⟨before,rb⟩ := reach_replay path
    have reach : Reach Round.program s v := replay_reach (xs:=before ++ ls)
      (by simp [replay_add,rb,Except.bind,r])
    exact ⟨⟨⟨w,hj⟩,s,init,reach⟩,w,prior.candidate,s,v,hj,init,reach,e,rfl⟩

theorem transfer {q old : Query} {h : Hit} (extendsOk : q.extendsOld old = true)
    (valid : Anchored old h) : Anchored q h := by
  simp only [Query.extendsOld,Bool.and_eq_true, decide_eq_true_eq] at extendsOk
  obtain ⟨⟨⟨⟨_,hdr⟩,_⟩,seats⟩,_⟩ := extendsOk
  obtain ⟨enc,s,⟨start,agrees⟩,w⟩ := valid
  exact ⟨enc,s,⟨start,by simpa only [Query.agrees,hdr,seats] using agrees⟩,w⟩

theorem page_anchored {p : Plan} {a hit} (rules : Interpretation p)
    (r : checkPage p.q (p.family a.cap) a = .ok (some hit)) : Anchored p.q hit := by
  obtain ⟨mem,s,start,ls,_,path,_⟩ := page_sound r
  exact ⟨rules.encodable ((assemble_exact ..).mp mem),s,start,replay_reach path⟩

/-- 对实际生产入口的任意一轮。任意先验命中队列均在有限步内耗尽。 -/
def scan (s : Session) (n : Nat) : Session :=
  {s with initial := s.plan.family 0, prior := [], turn := 2*n+1, address := diagonal n}

theorem scan_result (s : Session) (n : Nat) :
    ((scan s n).one).map Prod.snd =
      checkPage s.plan.q (s.plan.family (diagonal n).cap) (diagonal n) := by
  have odd : (2*n+1)%2 ≠ 0 := by omega
  have same : (if (diagonal n).cap == 0 then s.plan.family 0
      else s.plan.family (diagonal n).cap) = s.plan.family (diagonal n).cap := by
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
    · rfl
  simp only [scan,Session.one,beq_iff_eq,odd,↓reduceIte] at *
  rw [same,← cachedPage_eq _ _ _ s.memo]
  cases cachedPage s.plan.q (s.plan.family (diagonal n).cap) (diagonal n) s.memo with
  | mk r _ => cases r <;> rfl

theorem session_union_iff (s : Session) (rules : Interpretation s.plan) (k : String) :
    (∃ n hit, (scan s n).one.map Prod.snd = .ok (some hit) ∧ gameKey hit.candidate = k)
      ↔ Original s.plan.q k := by
  simp only [scan_result]
  exact union_iff _ rules k

theorem begin_total (q : Query) (c : Json) : ∃ o, begin? q c = .ok o := by
  cases e : Casting.parse c with
  | error _ => exact ⟨none, by simp [begin?,e]; rfl⟩
  | ok r =>
    obtain ⟨s,init,_⟩ := Installed.initial e
    cases h : q.agrees c s <;>
      simp [begin?,e,init,h,Bind.bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

theorem page_total (q : Query) (f : Family Json) (a : Address) :
    ∃ hit, checkPage q f a = .ok hit := by
  by_cases h : a.page ≥ f.size
  · exact ⟨none, by simp [checkPage,h]; rfl⟩
  cases he : f.get a.page with
  | none => exact ⟨none, by simp [checkPage,h,he]; rfl⟩
  | some c =>
    obtain ⟨o,ho⟩ := begin_total q c
    cases o with
    | none => exact ⟨none, by simp [checkPage,h,he,inspectCandidate,ho]; rfl⟩
    | some s =>
      have ok := total (c:=c) (s:=s) ⟨s,(start_iff.mp ho).1,.initial⟩ {} q.target (q.budget a.cap)
      exact ⟨_, by simp [checkPage,h,he,inspectCandidate,ho,ok]; rfl⟩

theorem visit (s : Session) (rules : Interpretation s.plan) (empty : s.prior = []) (init : s.initial = s.plan.family 0) :
    ∃ next h, s.one = .ok (next,h) ∧ next.plan = s.plan ∧ next.turn = s.turn + 1 ∧
      next.prior = [] ∧ next.initial = s.initial ∧
      next.address = (if s.turn % 2 == 0 then s.address else s.address.next) ∧
      (∀ hit ∈ h, Anchored s.plan.q hit ∧ Original s.plan.q (gameKey hit.candidate)) := by
  let breadth := s.turn % 2 == 0
  let a := if breadth then Address.mk 0 (s.turn / 2) else s.address
  have fs : (if a.cap == 0 then s.initial else s.plan.family a.cap) = s.plan.family a.cap := by
    split
    · rename_i he
      rw [beq_iff_eq.mp he,init]
    · rfl
  obtain ⟨h,page⟩ := page_total s.plan.q (s.plan.family a.cap) a
  let next := {s with memo := (cachedPage s.plan.q (s.plan.family a.cap) a s.memo).2, turn := s.turn+1, address := if breadth then s.address else a.next}
  refine ⟨next,h,?_,rfl,rfl,empty,rfl,?_,?_⟩
  · dsimp only [a,breadth] at fs page
    simp only [Session.one,empty,fs,cachedPage_eq,page,next]
    rfl
  · change (if breadth then s.address else a.next) = _
    dsimp [a,breadth]
    split <;> rfl
  · intro hit mem
    rw [Option.mem_def.mp mem] at page
    exact ⟨page_anchored rules page,every_page rules.encodable page⟩

theorem resume (s : Session) (x : Hit) (xs : List Hit) (waiting : s.prior = x :: xs)
    (valid : Anchored s.plan.q x) :
    ∃ h, s.one = .ok ({s with prior := xs},h) ∧
      ∀ hit ∈ h, Anchored s.plan.q hit ∧ Original s.plan.q (gameKey hit.candidate) := by
  obtain ⟨root,start,path⟩ := valid.2
  have noerr := total (c:=x.candidate) (s:=x.state) ⟨root,start.1,path⟩ {}
    s.plan.q.target (s.plan.q.budget 0)
  let r := search {} s.plan.q.target x.state (s.plan.q.budget 0)
  have ok : extendHit s.plan.q x = .ok (r.hit.map (Hit.mk x.candidate)) := by
    simp only [extendHit,noerr,Bool.false_eq_true,↓reduceIte]
    rfl
  refine ⟨r.hit.map (Hit.mk x.candidate),?_,?_⟩
  · simp only [Session.one,waiting,ok]
    rfl
  · intro hit mem
    exact extend_sound valid (by rw [ok,Option.mem_def.mp mem])

/-- 对任意固定长度的静默段，余深照原始步递减，消息计数不参与深度归纳。 -/
theorem longer {root t : State} {h : Target} {ls : List Label}
    (law : PlacementLaw h root) (path : replay Round.program root ls = .ok t)
    (same : exactView h t = true) (d : Nat) (enough : ls.length ≤ d) :
    (search {} h root d).hit.isSome = true :=
  search_complete law .initial ⟨ls,enough,path,same⟩

end Joint
