import Rules.FriendlyReviewEntry
namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby)
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000


def WithoutWinner (row : Row) := ∃ k t, row.lookup "winners" = some (.many k t [])

theorem none_at_field {lib s env k t}
    (read : eval lib s env (f "winners") = .ok (.many k t [])) : WithoutWinner s.now := by
  rw [f,eval.eq_3,readAt] at read
  exact ⟨_,_,need_hit read⟩

theorem none_at_lock {lib s env k t a b marks}
    (read : eval lib s env (winning a b marks) = .ok (.many k t [])) : WithoutWinner s.now := by
  rw [winning] at read
  obtain ⟨h,test,run⟩ := Log.cond_value read
  cases h
  · exact none_at_field run
  · obtain ⟨_,_,prior⟩ := Finale.Answers.empty_run (and_yes test).1
    exact none_at_field prior

theorem none_at_call {s env}
    (read : eval program.library s env (empty Phase.win) = .ok (.b true)) : WithoutWinner s.now := by
  have link : locate "LL.验锁" program.library =
      some (⟨"LL.验锁","阶段名",Casting.textT,seqT Deal.seatT,lockAt (v "阶段名")⟩,
        rest program.library "LL.验锁") := rfl
  obtain ⟨_,_,ev⟩ := Finale.Answers.empty_run read
  obtain ⟨_,_,ran⟩ := extracted link ev
  rw [lockAt] at ran
  obtain ⟨h,_,r⟩ := Log.cond_value ran
  cases h
  · simp only [Bool.false_eq_true,if_false] at r
    obtain ⟨j,_,value⟩ := Log.cond_value r
    cases j
    · exact none_at_field value
    · exact none_at_lock (a := "A") (b := 5) (marks := "死亡") value
  · exact none_at_lock (a := "B") (b := 6) (marks := "沟通") r

def viaTail (e : E × Machine.Exit) : Bool := match target e.2 with
  | .jump k => !nearby k || (Rule.Progress.stops.contains k && Phase.starts Phase.stay e.1)
  | _ => true
theorem tail_graph : anyNode.effect.exits.all viaTail := by decide +kernel

theorem next_tail {c first s t k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt "任意步尾")
    (path : Leg s t) (again : t.pc = pcAt k) (keys : k ∈ Rule.Progress.returnsTo) :
    (∃ l, step program s l = .ok t) ∧ WithoutWinner s.now := by
  have subset : Rule.Progress.returnsTo ⊆ stops := by decide
  cases path with
  | halt =>
    have eq := same_pc (again.symm.trans pc)
    exact False.elim ((by decide : "任意步尾" ∉ Rule.Progress.returnsTo) (eq ▸ keys))
  | step skip edge next =>
    have raw := (reviewStep_iff.mp edge).1
    obtain ⟨n,env,g,out,e⟩ := transit verified init reach raw
    have node : n.node = anyNode := by_key e.mem (same_pc (e.pc.symm.trans pc)) rfl
    have prior := Reach.extend reach raw
    obtain ⟨j,src⟩ := next.live init prior again
    have near : nearby j = true := List.any_eq_true.mpr ⟨k,keys,List.contains_iff_mem.mpr
      (path_front verified init prior next src again (subset keys))⟩
    have rule : viaTail (g,out) = true := List.all_eq_true.mp tail_graph _ (node ▸ e.entry)
    simp only [viaTail,e.jump src,near,Bool.not_true,Bool.false_or,Bool.and_eq_true] at rule
    obtain ⟨_,_,read⟩ := none_at_call (and_yes (Phase.starts_yes rule.2 e.guard)).1
    rw [Rule.Progress.winner_at e.mem] at read
    cases next with
    | halt => exact ⟨⟨_,raw⟩,_,_,read⟩
    | step off _ _ => exact False.elim (off _ (List.contains_iff_mem.mp rule.1) src)

def opts := expr "G7.回应"
def forced := opts.size.eq (.n 1)
def autoNo := (Casting.get (nth opts) (act "")).first.eq (txt "拒绝")
def accepted := V.many .seq optionT [stopV "接受"]

theorem always_j {s env lib}
    (five : s.now.lookup "phase" = some (.key "文本" "5")) :
    eval lib s env (isJ actorSeat) = .ok (.b true) := by
  simp [isJ,actorSeat,chooser,eval.eq_6,E.eq,E.key,E.n,txt,seat,f,eval.eq_3,eval.eq_5,
    eval.eq_1,five,readAt,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]

theorem only_yes {s env y}
    (five : s.now.lookup "phase" = some (.key "文本" "5"))
    (ev : eval program.library s env opts = .ok y) : y = accepted := by
  obtain ⟨_,_,responseValue⟩ := extracted reply_site ev
  simp only [pureDef,response,eval.eq_7] at responseValue
  obtain ⟨_,_,run⟩ := ok_bind responseValue
  obtain ⟨flag,when,selected⟩ := Log.cond_value run
  have yes : flag = true := by
    simp only [someOf,List.foldr] at when
    obtain ⟨b,_,next⟩ := Log.cond_value when
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at next
    · rw [either,Death.eval_cond (always_j five),if_pos rfl,E.b,eval.eq_1] at next
      cases next
      rfl
    · rw [E.b,eval.eq_1] at next
      cases next
      rfl
  rw [yes,if_pos rfl] at selected
  simp only [Round.singleton,Flow.grantOne,E.one,act,E.pair,txt,E.key,args0,E.empty,
    eval.eq_1,eval.eq_4,eval.eq_5] at selected
  cases selected
  rfl

theorem no_j_auto {s env}
    (yes : eval program.library s env autoNo = .ok (.b true)) :
    s.now.lookup "phase" ≠ some (.key "文本" "5") := by
  intro five
  rw [autoNo,E.eq,eval.eq_5] at yes
  obtain ⟨_,head,eq⟩ := ok_bind yes
  rw [E.first,eval.eq_4] at head
  obtain ⟨_,picked,h⟩ := ok_bind head
  rw [Casting.get,eval.eq_5] at picked
  obtain ⟨_,cell,rest⟩ := ok_bind picked
  rw [nth,eval.eq_5] at cell
  obtain ⟨_,optsEq,one⟩ := ok_bind cell
  rw [only_yes five optsEq,E.n,eval.eq_1] at one
  cases one
  simp only [act,E.pair,txt,E.key,args0,E.empty,eval.eq_5,eval.eq_1] at rest
  cases rest
  cases h
  rw [txt,E.key,eval.eq_1] at eq
  simp [Pure.pure,Except.pure,Bind.bind,Except.bind,Binary.apply,accepted] at eq

theorem no_j_manual {s env}
    (yes : eval program.library s env (no forced) = .ok (.b true)) :
    s.now.lookup "phase" ≠ some (.key "文本" "5") := by
  intro five
  have wrong := unnot yes
  rw [forced,E.eq,eval.eq_5] at wrong
  obtain ⟨_,head,eq⟩ := ok_bind wrong
  rw [E.size,eval.eq_4] at head
  obtain ⟨_,ev,sz⟩ := ok_bind head
  rw [only_yes five ev] at sz
  cases sz
  rw [E.n,eval.eq_1] at eq
  simp [Pure.pure,Except.pure,Bind.bind,Except.bind,Binary.apply,accepted] at eq

def routeFor (r : E) := both (no r) (empty lockedB)
def ResponseAt (node : Node) (r : E) :=
  node.point = 201 ∧ node.effect.pre = [] ∧ node.effect.patch = acceptPatch r ∧
  node.effect.exits = Flow.fork (routeFor r) "友好发动" "任意步尾" ∧
  (r = autoNo ∨ node.guard = no forced)

theorem reply_node {n} (mem : n ∈ program.nodes) (key : n.key = "拒绝判定") :
    ∃ r, ResponseAt n r := by
  have listed : n ∈ named "拒绝判定" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr key⟩
  rw [show named "拒绝判定" = [slot 3,slot 4] by rfl] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl
  · exact ⟨autoNo,rfl,rfl,rfl,rfl,.inl rfl⟩
  · exact ⟨declined,rfl,rfl,rfl,rfl,.inr rfl⟩

theorem taken_as_deny {s t l n env g out r}
    (e : Transit s t l n env g out)
    (shape : ResponseAt n.node r)
    (pc : t.pc = pcAt "任意步尾") (emptyAfter : WithoutWinner t.now) :
    eval program.library (atPoint s n.node.point) (env ++ n.env) r = .ok (.b true) := by
  obtain ⟨_,pre,patch,exits,_⟩ := shape
  have choice := e.entry
  rw [exits,Flow.fork] at choice
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with a|b
  · cases a
    have hit := same_pc ((e.link (k := "友好发动") rfl).symm.trans pc)
    exact False.elim ((by decide : "友好发动" ≠ "任意步尾") hit)
  · cases b
    have wrong := unnot e.guard
    have pos : ("winners",E.cond r (f "winners") lockedB) ∈ n.node.effect.patch := by
      rw [patch]; exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩
    obtain ⟨_,ev,write⟩ := simple_lookup e.run e.bound pre pos
    rcases Rule.Progress.or_cond ev with ⟨yes,_⟩|⟨nope,value⟩
    · exact yes
    · obtain ⟨_,_,absent⟩ := emptyAfter
      rw [write] at absent
      rw [Option.some.inj absent] at value
      change eval program.library (restrict program.schema n.node.point (snapshot s))
        (env ++ n.env) (both (no r) (empty lockedB)) = _ at wrong
      simp [both,no,empty,E.eq,E.size,E.n,E.b,eval.eq_6,eval.eq_5,eval.eq_4,eval.eq_1,
        nope,value,Unary.apply,Binary.apply,Pure.pure,Except.pure,Bind.bind,Except.bind] at wrong

structure Rejected (m d : State) : Prop where
  phase : m.now.lookup "phase" ≠ some (.key "文本" "5")
  dated : ∃ env val, eval program.library (atPoint m 201) env refused = .ok val ∧
    d.now.lookup "friendRejected" = some val
  paid : ∃ env val, eval program.library (atPoint m 201) env refusalMeter = .ok val ∧
    d.now.lookup "meter" = some val
  uses : d.now.lookup "friendUses" = m.now.lookup "friendUses"

theorem refused_record {s t l n env g out r}
    (e : Transit s t l n env g out)
    (shape : ResponseAt n.node r)
    (pc : t.pc = pcAt "任意步尾") (emptyAfter : WithoutWinner t.now) :
    Rejected s t := by
  have denied := taken_as_deny e shape pc emptyAfter
  obtain ⟨pt,pre,patch,_,decideAt⟩ := shape
  have write : ∀ k term old, (k,E.cond r term old) ∈ acceptPatch r →
      ∃ env val, eval program.library (atPoint s 201) env term = .ok val ∧ t.now.lookup k = some val := by
    intro k term old mem
    obtain ⟨v,ev,look⟩ := simple_lookup e.run e.bound pre (patch.symm ▸ mem)
    change eval program.library (atPoint s n.node.point) (env ++ n.env) (.cond r term old) = _ at ev
    rw [Death.eval_cond denied,if_pos rfl,pt] at ev
    exact ⟨_,_,ev,look⟩
  obtain ⟨_,_,ev,look⟩ := write "friendUses" (f "friendUses") nextUses (List.mem_iff_getElem?.mpr ⟨7,rfl⟩)
  have vis : grant program.schema 201 .now "friendUses" = some (seqT recordT) := by decide +kernel
  rw [f,eval.eq_3,readAt] at ev
  refine ⟨?_,write _ _ (f "friendRejected") (List.mem_iff_getElem?.mpr ⟨1,rfl⟩),
    write _ _ (f "meter") (List.mem_iff_getElem?.mpr ⟨0,rfl⟩),
    look.trans ((need_hit ev).symm.trans (visible_lookup vis _))⟩
  intro eq
  have viewed := (Rule.Progress.phase_at e.mem).trans eq
  rcases decideAt with rfl|manual
  · exact no_j_auto denied viewed
  · have active := e.active
    rw [manual] at active
    exact no_j_manual active viewed

theorem reply_branches {c first m t k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first m) (pc : m.pc = pcAt "拒绝判定")
    (path : Leg m t) (again : t.pc = pcAt k) (keys : k ∈ Rule.Progress.returnsTo) :
    (∃ d l, step program m l = .ok d ∧ d.pc = pcAt "友好发动" ∧ Leg d t ∧
      d.now.lookup "activeUse" = m.now.lookup "activeUse") ∨
    (∃ d l, step program m l = .ok d ∧ d.pc = pcAt "任意步尾" ∧ Rejected m d ∧
      ∃ a, step program d a = .ok t) := by
  cases path with
  | halt =>
    have eq := same_pc (again.symm.trans pc)
    exact False.elim ((by decide : "拒绝判定" ∉ Rule.Progress.returnsTo) (eq ▸ keys))
  | @step _ d _ l skip edge next =>
    have raw := (reviewStep_iff.mp edge).1
    obtain ⟨n,env,g,out,e⟩ := transit verified init reach raw
    obtain ⟨r,shape⟩ := reply_node e.mem (same_pc (e.pc.symm.trans pc))
    have choice := e.entry
    rw [shape.2.2.2.1,Flow.fork] at choice
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    rcases choice with a|b
    · cases a
      refine .inl ⟨d,l,raw,e.link rfl,next,?_⟩
      have no : eval program.library (atPoint m n.node.point) (env ++ n.env) r = .ok (.b false) :=
        unnot (and_yes e.guard).1
      have pos : ("activeUse",E.cond r absentUse (f "activeUse")) ∈ n.node.effect.patch := by
        rw [shape.2.2.1]; exact List.mem_iff_getElem?.mpr ⟨5,rfl⟩
      obtain ⟨_,ev,look⟩ := simple_lookup e.run e.bound shape.2.1 pos
      have vis : grant program.schema n.node.point .now "activeUse" = some (.opt useT) := by
        rw [shape.1]; decide +kernel
      unfold atPoint at no
      rw [Death.eval_cond no,if_neg (by decide),f,eval.eq_3,readAt] at ev
      exact look.trans ((need_hit ev).symm.trans (visible_lookup vis _))
    · cases b
      have dest := e.link (k := "任意步尾") rfl
      obtain ⟨last,none⟩ := next_tail verified init (.extend reach raw) dest next again keys
      exact .inr ⟨d,l,raw,dest,refused_record e shape dest none,last⟩

end Rule.Friendly.Evidence.Gift
