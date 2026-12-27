import Rules.EventKeyDusk

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Invariant
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def liveKeys := ["任意提交","任意完成","尸密提交","尸密尾","事件尾提交","事件尾完成","日末提交","日末完成",
  "九附身提交","九附身尾","九强制提交","九强制完成","异界提交","友好后段",
  "友好触发死亡","友好触发增加","友好巫师升槽","友好返回",
  "妹妹外层触发死亡","妹妹外层触发增加","妹妹外层巫师升槽","妹妹外层返回"] ++
  triggers.flatMap (fun r => [r.1,r.1 ++ "提交",r.1 ++ "尾",r.1 ++ "再"]) ++
  (List.range Event.stageCount).flatMap (fun i => [Event.address "七提交" i,Event.address "七返回" i])
def active : Target → Bool
  | .jump k => liveKeys.contains k
  | _ => false
def actionFive := E.cond Round.isAct actionRequests (f "deathRequests")
def actionNine := E.cond Round.isAct actionRequests (.cond Round.dayOver (Death.loss Stock.nowId) Death.empty)
def firstSerial := E.cond Round.isAct Stock.nowId (f "serial")
def lastSerial := E.cond (either Round.isAct Round.dayOver) Stock.nowId (f "serial")
def completion := expr "G7.完成死亡"
def release := V.many .bag Death.requestTy []
def special (n : Node) (g : E) (dst : Target) :=
  !liveKeys.contains n.key && prior n "deathRequests" &&
    ((has n "serial" firstSerial && has n "deathRequests" actionFive &&
      (active dst || sameE g Round.isFriend ||
        sameE g (both Round.isEnd (empty (.call "LL.验锁" (txt "6")))) ||
        sameE g (both Round.isEnd (no (empty (.call "LL.验锁" (txt "6"))))))) ||
    (has n "serial" lastSerial && has n "deathRequests" actionNine && n.effect.pre.isEmpty &&
      (active dst || sameE g (both Round.isEnd (no Round.dayOver)))))
def sourceRow (n : Node) :=
  (has n "serial" Stock.nowId && n.effect.patch.any fun p =>
    p.1 == "deathRequests" && (sameE p.2 completion || inspect currentLeaf p.2 stampPath)) ||
  (has n "sources" dusk && has n "deathRequests" duskRequests) ||
  ((List.range Event.stageCount).any (fun i => n.key == Event.address "七段" i))

def validDeath (n : Node) (g : E) (dst : Target) :=
  (frame n "deathRequests" && (!liveKeys.contains n.key ||
    (active dst && frame n "serial" && frame n "sources"))) ||
  preReset n "deathRequests" release || has n "deathRequests" Death.empty ||
  (active dst && sourceRow n) || special n g dst

def deathChecks (n : Node) := n.effect.exits.all fun p =>
  validDeath n p.1 (target p.2) && decide (target p.2 ≠ .nested)

theorem death_shapes : Round.program.nodes.all deathChecks = true := by decide +kernel

private theorem jump_dest {lib s env tail fromKey toKey}
    (land : Machine.transfer lib s env tail (Flow.jump fromKey) = .ok (pcAt toKey)) :
    fromKey = toKey := by cases land; rfl

theorem incoming {s u : State} {n : Normal} {env g out}
    (member : n.node ∈ Round.program.nodes)
    (hit : (g,out) ∈ n.node.effect.exits)
    (land : Machine.transfer Round.program.library (restrict Round.program.schema n.node.point (snapshot s))
      env n.tail out = .ok u.pc) :
    validDeath n.node g (target out) = true ∧
      (active (target out) = true → ∀ k, u.pc = pcAt k → k ∈ liveKeys) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp death_shapes _ member) (g,out) hit
  refine ⟨(Bool.and_eq_true_iff.mp ok).1,?_⟩
  intro started k pc
  rw [pc] at land
  match out with
  | .push (.unit ⟨_,[]⟩) =>
    rw [← jump_dest land]
    exact List.contains_iff_mem.mp started
  | .endGame _ | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

def NoClaims (s : State) := items s.now "deathRequests" = []
def Associated (s : State) := ∀ a x, V.pair a x ∈ items s.now "deathRequests" →
  a ∈ items s.now "sources" ∨ a = V.n (nat s.now "serial")
def Coherent (s : State) := Associated s ∧ (∀ k, s.pc = pcAt k → k ∉ liveKeys → NoClaims s)
theorem empty_coherent {s} (none : NoClaims s) : Coherent s :=
  ⟨fun x y h => False.elim (by rw [none] at h; contradiction),fun _ _ _ => none⟩

theorem associated {s v P}
    (look : s.now.lookup "deathRequests" = some v)
    (tag : InPath P stampPath v)
    (allowed : ∀ a, P a → a ∈ items s.now "sources" ∨ a = V.n (nat s.now "serial")) :
    Associated s := by
  intro a x h
  rw [items,look] at h
  cases v <;> try contradiction
  exact allowed a (tag _ ⟨_,_,_,rfl,h⟩ _ _ rfl)

structure Layer (s u : State) (n : Node) (env : Row) (mid : Snapshot) (ids : List Nat)
    (prep : Row) : Prop extends Read s n mid ids where
  first : writesAt Round.program n (snapshot s) env n.effect.pre = .ok prep
  installed : install Round.program.schema n.point (snapshot s) prep = .ok mid
  after : ∀ k x, (k,x) ∈ n.effect.patch →
    ∃ v, eval Round.program.library (view mid) env x = .ok v ∧ u.now.lookup k = some v

theorem layer {s u n l env k x}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (hw : (k,x) ∈ n.node.effect.patch) :
    ∃ mid ids prep, Layer s u n.node (env ++ n.env) mid ids prep := by
  obtain ⟨before,mid,v,w,inst,e,read⟩ := commit_lookup run bound hw
  obtain ⟨ids,lookup,frozen⟩ := available (install_complete full inst)
    source_visible.1 source_visible.2.1
  have same (k : String) := before_value (s := s) (n := n.node) (env := env ++ n.env) (k := k) w inst
  refine ⟨mid,ids,before,⟨⟨?_,?_,same,?_⟩,w,inst,?_⟩⟩
  · rw [(install_frame inst).2.1,snapshot,List.length_map] at frozen
    exact frozen
  · rw [items,← same _ (checked m).2.2.1,lookup]; rfl
  · intro nil
    rw [List.isEmpty_iff.mp nil] at w
    cases w; cases inst; rfl
  · intro field term written
    obtain ⟨_,_,v,w',inst',e',lookup⟩ := commit_lookup run bound written
    cases Except.ok.inj (w.symm.trans w')
    cases Except.ok.inj (inst.symm.trans inst')
    rw [actual_view m] at e'
    exact ⟨v,e',lookup⟩

end Rule.Source
