import Inverse.OpeningProof
import Rules.FinaleReach
import Space.SafetyFrame
import Space.SafetyWrite

/-! 首盘截点。见 docs/inverse/opening-rules.md 第 1 节。
    先证明正向任意成功路径均不改初见，再按整步截去全部授权席都不可见的尾部。 -/
namespace Inverse.Cutoff
open Lean Rule Rule.Machine Rule.Space.Safety

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private def fields := ["m","talk","loops","days","d","calendar"]
private def roots := ["F4.秘密许可","F4.公开日历","F4.公开规则","F4.公开身份","F4.公开事件",
  "F1.规则","F1.身份","F1.事件"]
private def view0 (s : State) := restrict Round.program.schema 0 (snapshot s)

private theorem granted : fields.all (fun k =>
    (grant Round.program.schema 0 .now k).isSome) = true := by decide +kernel

private theorem fixedRoots : sealedReads Round.program.library fields roots = true := by
  decide +kernel

private theorem neverWritten : Round.program.nodes.all (fun n =>
    fields.all fun k => !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains k) = true := by
  decide +kernel

private theorem fixed {s t} (path : Reach Round.program s t) :
    EqualOn (view0 t) (view0 s) fields := by
  intro k hk
  obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp granted k hk)
  unfold view0
  simp only [restrict,visible_lookup g,snapshot]
  induction path with
  | initial => rfl
  | extend _ edge ih =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,member,_⟩ := Rule.Space.Cost.normalized_offer norm
    have absent := List.all_eq_true.mp (List.all_eq_true.mp neverWritten n.node member) k hk
    exact (untouched exec (by simpa using absent)).trans ih

/-- 初见的逐字段输入由正式程序的读写范围锁定，原始标签数和静默步数均不受限。 -/
theorem first_reach {s t} (path : Reach Round.program s t) (c : Json) (i : String) :
    Protocol.first Round.program t c i = Protocol.first Round.program s c i := by
  have read := fun e => frame_eval (fixed path) Round.program.library fixedRoots e []
  have secret := read (.call "F4.秘密许可" (.key "席" i)) (by rfl)
  have m := read (.field .now "m") (by decide)
  have talk := read (.field .now "talk") (by decide)
  have loops := read (.field .now "loops") (by decide)
  have days := read (.field .now "days") (by decide)
  have duel := read (.field .now "d") (by decide)
  have cal := read (Casting.expr "F4.公开日历") (by decide)
  have rules := read (Casting.expr "F4.公开规则") (by decide)
  have roles := read (Casting.expr "F4.公开身份") (by decide)
  have events := read (Casting.expr "F4.公开事件") (by decide)
  unfold view0 at *
  simp only [Protocol.first,secret,List.mapM_cons,List.mapM_nil,m,talk,loops,days,duel,cal,
    rules,roles,events]

def visible (s : State) (i : String) : List Observation.Message :=
  s.log.flatMap fun e => project i e.messages

theorem visible_eq (s : State) (i : String) :
    observe s i s.log.length = some (visible s i) := by simp [observe,visible]

theorem visible_prefix {s t} (path : Reach Round.program s t) (i : String) :
    (visible s i).IsPrefix (visible t i) := by
  induction path with
  | initial => exact ⟨[],by simp⟩
  | extend _ edge ih =>
    obtain ⟨_,_,h,_⟩ := exact_event edge
    have e := h i
    rw [visible_eq] at e
    rw [Option.some.inj e]
    exact ih.trans (List.prefix_append _ _)

/-- 原始整步后缀对全部获授权席都静默。允许其它席位收到消息。 -/
def Silent (a : Audience) (s t : State) : Prop :=
  ∀ i ∈ a.seats, visible s i = visible t i

theorem silent_history {a s t} (path : Reach Round.program s t) (silent : Silent a s t)
    (c : Json) : observeHistory a c s = observeHistory a c t := by
  apply history_congr (fun i _ => (first_reach path c i).symm)
  intro i hi
  rw [visible_eq,visible_eq,silent i hi]

/-- 两端的可见记录相同即保证每个中间整步都无新增消息。 -/
theorem silent_middle {a s t u} (left : Reach Round.program s u) (right : Reach Round.program u t)
    (silent : Silent a s t) : Silent a s u ∧ Silent a u t := by
  have eq : Silent a s u := by
    intro i hi
    have l := visible_prefix left i
    have r := visible_prefix right i
    rw [← silent i hi] at r
    exact l.eq_of_length (Nat.le_antisymm l.length_le r.length_le)
  exact ⟨eq,fun i hi => (eq i hi).symm.trans (silent i hi)⟩

/-- 保留到最后一条可见整步。若没有可见消息就停在初态。 -/
def Trimmed (a : Audience) (s u : State) : Prop :=
  u = s ∨ ∃ v l, Reach Round.program s v ∧ step Round.program v l = .ok u ∧ ¬ Silent a v u

theorem trim {a s t} (path : Reach Round.program s t) :
    ∃ u, Reach Round.program s u ∧ Reach Round.program u t ∧ Silent a u t ∧ Trimmed a s u := by
  induction path with
  | initial => exact ⟨_,.initial,.initial,fun _ _ => rfl,.inl rfl⟩
  | @extend v t l prev edge ih =>
    by_cases quiet : Silent a v t
    · obtain ⟨u,left,right,eq,base⟩ := ih
      exact ⟨u,left,.extend right edge,fun i m => (eq i m).trans (quiet i m),base⟩
    · exact ⟨t,.extend prev edge,.initial,fun _ _ => rfl,.inr ⟨v,l,prev,edge,quiet⟩⟩

theorem replay_log {s t labels} (run : replay Round.program s labels = .ok t) :
    t.log.map Event.label = s.log.map Event.label ++ labels := by
  induction labels generalizing s with
  | nil => cases run; simp
  | cons x xs ih =>
    cases e : step Round.program s x with
    | error => simp [replay,e,Except.bind] at run
    | ok u =>
      obtain ⟨_,log,_⟩ := exact_event e
      rw [ih (s := u) (by simpa [replay,e,Except.bind] using run),log]
      simp

/-- 截点在原证人标签列上，不以另一条碰巧同观察的路径替代。 -/
theorem split_replay {s t u labels} (run : replay Round.program s labels = .ok t)
    (left : Reach Round.program s u) (right : Reach Round.program u t) :
    ∃ xs ys, labels = xs ++ ys ∧ replay Round.program s xs = .ok u ∧
      replay Round.program u ys = .ok t := by
  obtain ⟨xs,hx⟩ := reach_replay left
  obtain ⟨ys,hy⟩ := reach_replay right
  have both : replay Round.program s (xs ++ ys) = .ok t := by
    rw [replay_add,hx]
    exact hy
  exact ⟨xs,ys,List.append_cancel_left ((replay_log run).symm.trans (replay_log both)),hx,hy⟩

theorem trim_replay {a s t c h labels} (run : replay Round.program s labels = .ok t)
    (matched : observeHistory a c t = .ok h) :
    ∃ xs ys u, labels = xs ++ ys ∧ replay Round.program s xs = .ok u ∧
      replay Round.program u ys = .ok t ∧ Silent a u t ∧ Trimmed a s u ∧
      observeHistory a c u = .ok h := by
  obtain ⟨u,left,right,silent,base⟩ := trim (a := a) (replay_reach run)
  obtain ⟨xs,ys,hxy,hx,hy⟩ := split_replay run left right
  exact ⟨xs,ys,u,hxy,hx,hy,silent,base,(silent_history right silent c).trans matched⟩

def isHand (m : Observation.Message) := m.1 == "手牌"

/-- 每席恰有一条手牌消息且它是末条。这里的输入是原始日志的逐席投影。 -/
def EndsInHands (a : Audience) (t : State) : Prop :=
  ∀ i ∈ a.seats, ((visible t i).filter isHand).length = 1 ∧
    (visible t i).getLast?.any isHand = true

def Received (a : Audience) (t : State) : Prop :=
  ∀ i ∈ a.seats, 0 < ((visible t i).filter isHand).length

/-- 已收齐手牌后，若终点仍符合首盘消息形状，则所取各席再也没有新增消息。 -/
theorem silent_after_hands {a s t} (path : Reach Round.program s t)
    (before : Received a s) (after : EndsInHands a t) : Silent a s t := by
  intro i hi
  obtain ⟨tail,eq⟩ := visible_prefix path i
  obtain ⟨count,last⟩ := after i hi
  rw [← eq,List.filter_append,List.length_append] at count
  rw [← eq,List.getLast?_append] at last
  cases e : tail.getLast? with
  | none => rw [← eq,List.getLast?_eq_none_iff.mp e,List.append_nil]
  | some m =>
    rw [e] at last
    have mem : m ∈ tail.filter isHand := List.mem_filter.mpr ⟨List.mem_of_getLast? e,last⟩
    have := List.length_pos_of_mem mem
    have := before i hi
    omega

theorem start_empty {c s} (init : start c = .ok s) : s.log = [] :=
  (Finale.initial_control init).1

theorem received_of_ends {a t} (shape : EndsInHands a t) : Received a t := by
  intro i hi
  rw [(shape i hi).1]
  exact Nat.zero_lt_one

theorem received_mono {a s t} (path : Reach Round.program s t) (got : Received a s) :
    Received a t := by
  intro i hi
  obtain ⟨tail,eq⟩ := visible_prefix path i
  rw [← eq,List.filter_append,List.length_append]
  exact Nat.lt_of_lt_of_le (got i hi) (Nat.le_add_right _ _)

/-- 首次收齐全部授权席手牌的整步。前态可能已经有某一席的手牌。 -/
def FirstHands (a : Audience) (s u : State) : Prop :=
  ∃ v l, Reach Round.program s v ∧ step Round.program v l = .ok u ∧
    ¬ Received a v ∧ EndsInHands a u

theorem first_of_trimmed {a s u} (empty : s.log = []) (base : Trimmed a s u)
    (ends : EndsInHands a u) : FirstHands a s u := by
  rcases base with rfl|⟨v,l,path,edge,audible⟩
  · obtain ⟨i,hi⟩ : ∃ i, i ∈ a.seats := by
      cases a <;> simp [Audience.seats]
    have count := (ends i hi).1
    simp [visible,empty] at count
  · exact ⟨v,l,path,edge,fun got =>
      audible (silent_after_hands (.extend .initial edge) got ends),ends⟩

theorem cut_hands {a s t c h} (init : start c = .ok s) (path : Reach Round.program s t)
    (matched : observeHistory a c t = .ok h) (shape : EndsInHands a t) :
    ∃ u, FirstHands a s u ∧ Reach Round.program u t ∧ Silent a u t ∧
      observeHistory a c u = .ok h := by
  obtain ⟨u,_,tail,silent,base⟩ := trim (a := a) path
  have ends : EndsInHands a u := by
    intro i hi
    rw [silent i hi]
    exact shape i hi
  exact ⟨u,first_of_trimmed (start_empty init) base ends,tail,silent,
    (silent_history tail silent c).trans matched⟩

theorem cut_hands_replay {a s t c h labels} (init : start c = .ok s)
    (run : replay Round.program s labels = .ok t) (matched : observeHistory a c t = .ok h)
    (shape : EndsInHands a t) :
    ∃ xs l ys v u, labels = xs ++ [l] ++ ys ∧ replay Round.program s xs = .ok v ∧
      step Round.program v l = .ok u ∧ replay Round.program u ys = .ok t ∧
      ¬ Received a v ∧ EndsInHands a u ∧ Silent a u t ∧ observeHistory a c u = .ok h := by
  obtain ⟨u,⟨v,l,left,edge,prev,ends⟩,right,silent,history⟩ :=
    cut_hands init (replay_reach run) matched shape
  obtain ⟨xs,hx⟩ := reach_replay left
  obtain ⟨ys,hy⟩ := reach_replay right
  have both : replay Round.program s (xs ++ [l] ++ ys) = .ok t := by
    rw [replay_add,replay_add,hx]
    simp [replay,Except.bind,edge,hy]
  have eq := List.append_cancel_left ((replay_log run).symm.trans (replay_log both))
  exact ⟨xs,l,ys,v,u,eq,hx,edge,hy,prev,ends,silent,history⟩

/-- 任意历史、任意剧本投影都能无条件限制到无静默末边的证人。 -/
theorem projected_trim_iff {P a h key} :
    OpeningProof.ProjectedSolution P a h key ↔
    ∃ w c r s t labels, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
      Casting.Valid r ∧ start c = .ok s ∧ replay Round.program s labels = .ok t ∧
      Trimmed a s t ∧ observeHistory a c t = .ok h ∧ P r = key := by
  constructor
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,path,hm,hk⟩
    obtain ⟨labels,run⟩ := reach_replay path
    obtain ⟨xs,_,u,_,left,_,_,base,eq⟩ := trim_replay run hm
    exact ⟨w,c,r,s,u,xs,hw,hd,hv,hs,left,base,eq,hk⟩
  · rintro ⟨w,c,r,s,t,_,hw,hd,hv,hs,run,_,hm,hk⟩
    exact ⟨w,c,r,s,t,hw,hd,hv,hs,replay_reach run,hm,hk⟩

/-- 将终点投影形状和路径截断分开。这里不假设 JSON 序列化的单射性。 -/
theorem projected_hands_iff {P : Row → String} {a h key} :
    (∃ w c r s t, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
      Casting.Valid r ∧ start c = .ok s ∧ Reach Round.program s t ∧
      EndsInHands a t ∧ observeHistory a c t = .ok h ∧ P r = key) ↔
    ∃ w c r s t, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
      Casting.Valid r ∧ start c = .ok s ∧ FirstHands a s t ∧
      observeHistory a c t = .ok h ∧ P r = key := by
  constructor
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,path,shape,hm,hk⟩
    obtain ⟨u,cut,_,_,eq⟩ := cut_hands hs path hm shape
    exact ⟨w,c,r,s,u,hw,hd,hv,hs,cut,eq,hk⟩
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,⟨v,l,path,edge,_,shape⟩,hm,hk⟩
    exact ⟨w,c,r,s,t,hw,hd,hv,hs,.extend path edge,shape,hm,hk⟩

/-- 消息规范化只调整单条消息内部的排列，保留种类、顺序和重数。 -/
private theorem message_kind {m n} (ok : Observation.message m = .ok n) : m.1 = n.1 := by
  rcases m with ⟨k,vs⟩
  unfold Observation.message at ok
  dsimp only at ok
  split at ok
  all_goals try obtain ⟨_,_,ok⟩ := Rule.Space.Cost.ok_bind ok
  all_goals cases ok; rfl

theorem kinds_kept {ms ns : List Observation.Message}
    (ok : ms.mapM Observation.message = .ok ns) : ms.map Prod.fst = ns.map Prod.fst := by
  induction ms generalizing ns with
  | nil => cases ok; rfl
  | cons m ms ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,ok⟩ := Rule.Space.Cost.ok_bind ok
    obtain ⟨_,many,ok⟩ := Rule.Space.Cost.ok_bind ok
    cases ok
    rw [List.map_cons,List.map_cons,message_kind one,ih many]

/-- 对齐首盘解析器逐席使用的布尔检查。 -/
def handCheck (ms : List Observation.Message) : Bool :=
  (ms.filter (fun m => m.1 == "手牌")).length == 1 &&
    ms.getLast?.any (fun m => m.1 == "手牌")

private def checkKinds (ks : List String) : Bool :=
  (ks.filter (· == "手牌")).length == 1 && ks.getLast?.any (· == "手牌")

private theorem handCheck_eq (ms : List Observation.Message) :
    handCheck ms = checkKinds (ms.map Prod.fst) := by
  unfold handCheck checkKinds
  rw [List.filter_map,List.length_map,List.getLast?_map]
  cases ms.getLast? <;> rfl

theorem handCheck_normalize {ms ns : List Observation.Message}
    (ok : ms.mapM Observation.message = .ok ns) : handCheck ms = handCheck ns := by
  rw [handCheck_eq,kinds_kept ok,← handCheck_eq]

theorem ends_normalized {a : Audience} {s : State}
    (shape : ∀ i ∈ a.seats, ∃ ms, (visible s i).mapM Observation.message = .ok ms ∧
      handCheck ms = true) : EndsInHands a s := by
  intro i hi
  obtain ⟨ms,ok,check⟩ := shape i hi
  rw [← handCheck_normalize ok] at check
  simpa only [handCheck,Bool.and_eq_true,beq_iff_eq] using check

open Rule.Space.Cost Rule.Control

def initialKeys := ["首队长","轮前","手下初区","字母","商议","复原","决战准备","答题","判定"]
private def allowed : Target → Bool
  | .done => true
  | .jump k => k == "轮初强制" || initialKeys.contains k
  | .nested => false

private theorem static_graph : (graph Round.program).all (fun arc =>
    !initialKeys.contains arc.source || (Finale.launch.contains arc && allowed arc.dest)) = true := by
  decide +kernel

private theorem initial_arc {k m d} (key : k ∈ initialKeys)
    (arc : (⟨k,m,d⟩ : Arc) ∈ graph Round.program) :
    (⟨k,m,d⟩ : Arc) ∈ Finale.launch ∧ allowed d = true := by
  simpa [key] using List.all_eq_true.mp static_graph _ arc

def NoRestore (log : List Machine.Event) : Prop :=
  ∀ e ∈ log, e.next ≠ pcAt "轮初强制"

theorem launch_before {log pc}
    (tape : Tape (graph Round.program) (pcAt "首队长") log pc)
    (before : NoRestore log) :
    Tape Finale.launch (pcAt "首队长") log pc ∧
    ∀ f tail, pc = .live (.run f) tail → f.address ∈ initialKeys := by
  induction tape with
  | nil =>
    refine ⟨.nil,?_⟩
    intro f tail eq
    cases eq
    exact List.mem_cons_self
  | @snoc xs f tail m d e _ arc fits landed ih =>
    obtain ⟨past,src⟩ := ih (fun a h => before a (List.mem_append_left _ h))
    obtain ⟨member,dest⟩ := initial_arc (src f tail rfl) arc
    refine ⟨.snoc past member fits landed,?_⟩
    intro g rest eq
    cases d with
    | nested => contradiction
    | done =>
      obtain ⟨_,_,endEq⟩ := landed
      rw [endEq] at eq
      contradiction
    | jump k =>
      change e.next = .live (.run ⟨k,[]⟩) tail at landed
      rw [landed] at eq
      cases eq
      have flat : Flat Finale.launch := Finale.launch_flat
      have plain := tape_plain flat past
      rcases plain with ⟨_,atK⟩|⟨_,_,fin⟩
      · cases atK
        simp only [allowed,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at dest
        exact dest.resolve_left fun h => before e (by simp) (h ▸ landed)
      · contradiction

/-- 终点刚进入轮初强制，所有更早事件均未进入该节点。 -/
def FirstRestore (t : State) : Prop :=
  t.pc = pcAt "轮初强制" ∧ NoRestore t.log.dropLast

theorem first_launch {c s u} (init : start c = .ok s) (path : Reach Round.program s u)
    (restored : FirstRestore u) :
    Tape Finale.launch (pcAt "首队长") u.log (pcAt "轮初强制") := by
  have tape := Finale.control_prefix init path
  obtain ⟨pc,before⟩ := restored
  rw [pc] at tape
  generalize u.log = log at tape before ⊢
  generalize last : pcAt "轮初强制" = p at tape ⊢
  cases tape with
  | nil => contradiction
  | @snoc xs f tail m d e old arc fits landed =>
    rw [List.dropLast_concat] at before
    obtain ⟨past,src⟩ := launch_before old before
    exact .snoc past (initial_arc (src f tail rfl) arc).1 fits landed

private abbrev Begins (xs : List Machine.Event) (k : String) :=
  Tape Finale.launch (pcAt "首队长") xs (pcAt k)

private theorem before_loop {xs} (t : Begins xs "轮前") : xs.length = 1 := by
  obtain ⟨ys,e,k,m,rfl,_,prev,src,_⟩ := (Finale.launch_previous t).2.1 rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp src)
  rw [(Finale.launch_previous prev).1 rfl]
  rfl

private theorem henchman {xs} (t : Begins xs "手下初区") : xs.length = 2 := by
  obtain ⟨ys,e,k,m,rfl,_,prev,src,_⟩ := (Finale.launch_previous t).2.2.1 rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp src)
  simp [before_loop prev]

private theorem letters {xs} (t : Begins xs "字母") : 2 ≤ xs.length ∧ xs.length ≤ 3 := by
  obtain ⟨ys,e,k,m,rfl,_,prev,src,_⟩ := (Finale.launch_previous t).2.2.2.1 rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at src
  rcases src with ⟨rfl,_⟩|⟨rfl,_⟩
  · simp [before_loop prev]
  · simp [henchman prev]

private theorem talk {xs} (t : Begins xs "商议") : 2 ≤ xs.length ∧ xs.length ≤ 4 := by
  obtain ⟨ys,e,k,m,rfl,_,prev,src,_⟩ := (Finale.launch_previous t).2.2.2.2.1 rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at src
  rcases src with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · simp [before_loop prev]
  · simp [henchman prev]
  · have := letters prev
    rw [List.length_append,List.length_singleton]
    omega

private theorem pre_restore {xs} (t : Begins xs "复原") : 3 ≤ xs.length ∧ xs.length ≤ 5 := by
  obtain ⟨ys,e,k,m,rfl,_,prev,src,_⟩ := (Finale.launch_previous t).2.2.2.2.2.1 rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at src
  have eq : k = "商议" := src.elim And.left And.left
  subst k
  have := talk prev
  rw [List.length_append,List.length_singleton]
  omega

/-- 完整正式图的初次复原在第 4 至 6 步，且该步为自动标签。 -/
theorem restore_length {c s u} (init : start c = .ok s) (path : Reach Round.program s u)
    (restored : FirstRestore u) :
    4 ≤ u.log.length ∧ u.log.length ≤ 6 ∧ u.log.getLast?.map Machine.Event.label = some automatic := by
  have t := first_launch init path restored
  obtain ⟨xs,e,k,m,eq,_,prev,src,fit⟩ := (Finale.launch_previous t).2.2.2.2.2.2.1 rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp src)
  have := pre_restore prev
  rw [eq,List.length_append,List.length_singleton]
  exact ⟨by omega,by omega,by simp [show e.label = automatic from fit]⟩

/-- 局部发牌条件。只需核对截点路径上的事件，不假设开局长度或观察判同。
    从发牌和发布表达式的推导见 HandSource.lean 中的 Hand.source。 -/
def HandSource (a : Audience) (u : State) : Prop :=
  ∀ e ∈ u.log, ∀ i ∈ a.seats,
    (0 < ((project i e.messages).filter isHand).length ↔ e.next = pcAt "轮初强制")

theorem restore_of_hands {a s u} (cut : FirstHands a s u) (source : HandSource a u) :
    FirstRestore u := by
  obtain ⟨v,l,_,edge,prior,ends⟩ := cut
  obtain ⟨ms,log,_⟩ := exact_event edge
  have got := received_of_ends ends
  unfold HandSource at source
  rw [log] at source
  constructor
  · apply Decidable.byContradiction
    intro notYet
    apply prior
    intro i hi
    have previous := got i hi
    unfold visible at previous
    rw [log,List.flatMap_append,List.flatMap_singleton,List.filter_append,
      List.length_append] at previous
    have last : ¬ 0 < ((project i ms).filter isHand).length :=
      fun added => notYet ((source _ (List.mem_append_right _ List.mem_cons_self) i hi).mp added)
    change 0 < ((visible v i).filter isHand).length +
      ((project i ms).filter isHand).length at previous
    omega
  · rw [log,List.dropLast_concat]
    intro e mem restored
    apply prior
    intro i hi
    have sent := (source e (List.mem_append_left _ mem) i hi).mpr restored
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos sent)
    obtain ⟨inEvent,kind⟩ := List.mem_filter.mp hm
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨e,mem,inEvent⟩,kind⟩)

/-- 在局部发牌条件下，原证人的整步前缀可落在第一次复原。 -/
theorem cut_restore {a s t c h} (init : start c = .ok s) (path : Reach Round.program s t)
    (matched : observeHistory a c t = .ok h) (shape : EndsInHands a t)
    (source : HandSource a t) :
    ∃ xs u, replay Round.program s xs = .ok u ∧ 4 ≤ xs.length ∧ xs.length ≤ 6 ∧
      xs.getLast? = some automatic ∧ FirstRestore u ∧ FirstHands a s u ∧
      Reach Round.program u t ∧ Silent a u t ∧ observeHistory a c u = .ok h := by
  obtain ⟨u,cut,tail,silent,hm⟩ := cut_hands init path matched shape
  have earlier : ∀ e ∈ u.log, e ∈ t.log := by
    clear silent hm matched shape path source
    induction tail with
    | initial => exact fun _ h => h
    | extend _ edge ih =>
      obtain ⟨_,log,_⟩ := exact_event edge
      rw [log]
      exact fun e m => List.mem_append_left _ (ih e m)
  have restored := restore_of_hands cut (fun e m => source e (earlier e m))
  have upto : Reach Round.program s u := by
    obtain ⟨_,_,prev,edge,_⟩ := cut
    exact .extend prev edge
  obtain ⟨lo,hi,last⟩ := restore_length init upto restored
  obtain ⟨xs,run⟩ := reach_replay upto
  have eq := replay_log run
  rw [start_empty init,List.map_nil,List.nil_append] at eq
  refine ⟨xs,u,run,?_,?_,?_,restored,cut,tail,silent,hm⟩
  · rw [← eq,List.length_map]; exact lo
  · rw [← eq,List.length_map]; exact hi
  · rw [← eq,List.getLast?_map]; exact last

end Inverse.Cutoff
