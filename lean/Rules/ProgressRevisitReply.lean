import Rules.ProgressRevisitInner

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem inner_yes {s env y u}
    (outer : s.now.lookup "outerUse" = some (.just u))
    (ev : eval program.library s env opts = .ok y) : y = accepted := by
  obtain ⟨_,_,responseValue⟩ := extracted reply_site ev
  simp only [pureDef,response,eval.eq_7] at responseValue
  obtain ⟨_,_,run⟩ := ok_bind responseValue
  obtain ⟨flag,when,selected⟩ := Log.cond_value run
  have yes : flag = true := by
    simp only [someOf,List.foldr] at when
    obtain ⟨b,condition,next⟩ := Log.cond_value when
    rw [innerUse,present,eval.eq_4,field_now outer] at condition
    cases condition
    rw [if_pos rfl,E.b,eval.eq_1] at next
    cases next
    rfl
  rw [yes,if_pos rfl] at selected
  simp only [Round.singleton,Flow.grantOne,E.one,act,E.pair,txt,E.key,args0,E.empty,
    eval.eq_1,eval.eq_4,eval.eq_5] at selected
  cases selected
  rfl

theorem inner_not_denied {s t l n env g out r u}
    (e : Transit s t l n env g out)
    (shape : ResponseAt n.node r)
    (outer : s.now.lookup "outerUse" = some (.just u))
    (pc : t.pc = pcAt "任意步尾") (emptyAfter : WithoutWinner t.now) : False := by
  have denied := taken_as_deny e shape pc emptyAfter
  have vis : grant program.schema n.node.point .now "outerUse" = some (.opt useT) := by
    rw [shape.1]; decide +kernel
  have read : (atPoint s n.node.point).now.lookup "outerUse" = some (.just u) :=
    (visible_lookup vis _).trans outer
  rcases shape.2.2.2.2 with rfl|guard
  · rw [autoNo,E.eq,eval.eq_5] at denied
    obtain ⟨_,head,eq⟩ := ok_bind denied
    rw [E.first,eval.eq_4] at head
    obtain ⟨_,picked,h⟩ := ok_bind head
    rw [Casting.get,eval.eq_5] at picked
    obtain ⟨_,cell,rest⟩ := ok_bind picked
    rw [nth,eval.eq_5] at cell
    obtain ⟨_,optsEq,one⟩ := ok_bind cell
    rw [inner_yes read optsEq,E.n,eval.eq_1] at one
    cases one
    simp only [act,E.pair,txt,E.key,args0,E.empty,eval.eq_5,eval.eq_1] at rest
    cases rest
    cases h
    rw [txt,E.key,eval.eq_1] at eq
    simp [Pure.pure,Except.pure,Bind.bind,Except.bind,Binary.apply,accepted] at eq
  · have active := e.active
    rw [guard] at active
    have wrong := unnot active
    rw [forced,E.eq,eval.eq_5] at wrong
    obtain ⟨_,head,eq⟩ := ok_bind wrong
    rw [E.size,eval.eq_4] at head
    obtain ⟨_,ev,sz⟩ := ok_bind head
    rw [inner_yes read ev] at sz
    cases sz
    rw [E.n,eval.eq_1] at eq
    simp [Pure.pure,Except.pure,Bind.bind,Except.bind,Binary.apply,accepted] at eq

theorem inner_successor {c first s m t l n env g out i k u}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (later : Reach program first m) (e : Transit s m l n env g out)
    (src : n.node.key = "拒绝判定") (atI : m.pc = pcAt i)
    (outer : s.now.lookup "outerUse" = some (.just u))
    (path : Leg m t) (again : t.pc = pcAt k) (keys : k ∈ Rule.Progress.returnsTo) :
    i ∈ pendingKeys ∧ m.now.lookup "activeUse" = s.now.lookup "activeUse" := by
  obtain ⟨r,shape⟩ := reply_node e.mem src
  have choice := e.entry
  rw [shape.2.2.2.1,Flow.fork] at choice
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with a|b
  · cases a
    have next := same_pc (atI.symm.trans (e.link (k := "友好发动") rfl))
    refine ⟨by rw [next]; decide,?_⟩
    have no : eval program.library (atPoint s n.node.point) (env ++ n.env) r = .ok (.b false) :=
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
    obtain ⟨_,none⟩ := next_tail verified init later dest path again keys
    exact False.elim (inner_not_denied e shape outer dest none)

end Rule.Friendly.Evidence.Gift
