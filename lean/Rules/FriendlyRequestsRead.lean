import Rules.FriendlyRequestsCompletion

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


structure Ticket (s m : State) (l : Label) (n : Normal) (env : Row) (g : E) (out : Machine.Exit) : Prop
    extends Transit s m l n env g out where
  empty : n.env = []
  selected : ∀ who query, n.node.offer = .select who query →
    ∃ x u, env = [("输入",x)] ∧
      eval program.library (atPoint s n.node.point) [] query = .ok u ∧ Has x u

theorem ticket {c first s m l}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (edge : step program s l = .ok m) :
    ∃ n env g out, Ticket s m l n env g out := by
  obtain ⟨n,norm,member,run⟩ := edge_iff.mp edge
  rcases (Finale.round_prefix init reach).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · obtain ⟨gs,env,tail,_,offer⟩ := resolve_necessary verified (Invariant.reachable_layout init reach).1
      (normalized_at pc norm)
    obtain ⟨name,mem,active⟩ := active_node gs
    obtain ⟨args,g,out,bound,hit,taken,land⟩ := Agree.taken_exit run
    rw [tail] at land
    refine ⟨n,args,g,out,⟨by rw [name]; exact pc,mem,Progress.yes_eval active,edge,run,bound,hit,taken,land⟩,env,?_⟩
    intro who query sel
    have inside := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
      ((accepts_iff _ _).mpr member)).2
    rw [sel,bindOffer] at offer
    obtain ⟨_,_,offer⟩ := ok_bind offer
    obtain ⟨_,_,offer⟩ := ok_bind offer
    obtain ⟨_,source,ok⟩ := ok_bind offer
    split at ok
    case h_2 => cases ok
    simp only [Pure.pure,Except.pure,Except.ok.injEq] at ok
    have pick := Prod.mk.inj ok
    rw [← (Prod.mk.inj pick.2).1] at inside
    change l.values ∈ List.map (fun v => [v]) _ at inside
    obtain ⟨a,seen,found⟩ := List.mem_map.mp inside
    rw [← (Prod.mk.inj pick.2).2,← found] at bound
    exact ⟨a,_,(Except.ok.inj bound).symm,source,_,_,_,rfl,seen⟩
  · simp [normalize,done] at norm

theorem explicit_eq {s lib env name i}
    (valid : eval lib s env (explicit name i) = .ok (.b true)) :
    eval lib s env active.first = .ok (.pair (.key "卡" name) (.n i)) := by
  obtain ⟨x,y,z⟩ := Progress.equal_values valid
  rw [byKey,E.pair,eval.eq_5,card,E.key,eval.eq_1,E.n,eval.eq_1] at z
  cases z
  exact y

theorem constant_explicit {s lib env alt name i} :
    eval lib s env (explicit name i) = eval lib s alt (explicit name i) := by
  simp only [explicit,hasKey,byKey,E.eq,E.first,active,emptyUse,Casting.get,card,E.pair,E.n,
    area,txt,E.key,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1,args0,E.empty]

theorem switch_target {s lib env out x}
    (chosen : eval lib s env (asLabels "复活" (singletonArgs atEnd)) = .ok out)
    (mem : Has x out) :
    ∃ y rows, eval lib s env atEnd = .ok rows ∧ Has y rows ∧
      ∀ k, y = word k → eval lib s [("输入",x)] (treeArg 0) = .ok (word k) := by
  rw [asLabels,collect] at chosen
  obtain ⟨u,_,_,_,src,inside,one,hit⟩ := unpack chosen mem
  rw [singletonArgs,collect] at src
  obtain ⟨a,_,_,_,dead,real,target,slot⟩ := unpack src inside
  have textEq := Agree.one_run target slot
  have label := Agree.one_run one hit
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5] at textEq
  simp only [act,E.pair,v,txt,E.key,eval.eq_1,eval.eq_2,eval.eq_5] at label
  refine ⟨a,_,dead,real,?_⟩
  rintro k rfl
  cases textEq; cases label
  simp only [treeArg,argAt,Casting.get,nth,Flow.x,v,E.n,E.second,txt,E.key,eval.eq_2,eval.eq_4,
    eval.eq_1,eval.eq_5]; rfl

end Rule.Ledger.Friend
