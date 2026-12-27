import Rules.ProgressOrdinal
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem selected_at {s t l k n who query}
    (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt k) (edge : step Round.program s l = .ok t)
    (only : rows k = [n]) (sel : n.offer = .select who query) :
    ∃ normal x u, normal.node = n ∧ normal.env = [] ∧ normal.tail = [] ∧
      execute Round.program s normal l = .ok t ∧
      bindValues normal.binding l.values = .ok [("输入",x)] ∧
      eval Round.program.library (view n.point s) [] query = .ok u ∧ Has x u := by
  obtain ⟨normal,norm,member,exec⟩ := edge_iff.mp edge
  obtain ⟨gs,env,tail,_,offer⟩ := resolve_necessary verified full (normalized_at pc norm)
  obtain ⟨key,on⟩ := active_node gs
  have location := listed key on
  rw [only,List.mem_singleton] at location
  have inside := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr member)).2
  rw [location,sel,bindOffer] at offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,source,ok⟩ := ok_bind offer
  split at ok
  case h_2 => cases ok
  simp only [Pure.pure,Except.pure,Except.ok.injEq] at ok
  have pick := Prod.mk.inj ok
  rw [← (Prod.mk.inj pick.2).1] at inside
  change l.values ∈ List.map (fun v => [v]) _ at inside
  obtain ⟨a,seen,mem⟩ := List.mem_map.mp inside
  exact ⟨_,a,_,location,env,tail,exec,by rw [← (Prod.mk.inj pick.2).2,← mem]; rfl,
    source,_,_,_,rfl,seen⟩

theorem Leg.halted {s t k} (leg : Leg s t) (pc : s.pc = pcAt k) (stop : k ∈ stops) : t = s := by
  cases leg with
  | halt => rfl
  | step off _ _ => exact False.elim (off k stop pc)

def onlyNext := [("判定","答题"),("轮初附身提交","轮初附身尾"),("轮初附身尾","轮初附身完成"),
    ("轮初附身完成","轮初步尾"),("轮初步尾","轮初任意")]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1700000 in
theorem forced_arcs : Finale.roundGraph.all (fun a => match a.dest with
    | .jump k => onlyNext.all (fun pair => a.source != pair.1 || k == pair.2)
    | _ => true) = true := by decide +kernel

theorem Leg.advance {c first s t k x y}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (path : Leg s t) (here : s.pc = pcAt x) (last : t.pc = pcAt k)
    (different : x ≠ k) (pair : (x,y) ∈ onlyNext) :
    ∃ m l, Machine.step Round.program s l = .ok m ∧ m.pc = pcAt y ∧ Leg m t := by
  cases path with
  | halt => exact False.elim (different (same_pc (here.symm.trans last)))
  | step _ edge path =>
    have raw := (reviewStep_iff.mp edge).1
    obtain ⟨n,_,_,_,e⟩ := transit verified init reach raw
    have name := same_pc (e.pc.symm.trans here)
    obtain ⟨j,mid⟩ := path.live init (.extend reach raw) last
    have gate := List.all_eq_true.mp forced_arcs _ e.arc
    simp only [e.jump mid] at gate
    have hit : (n.node.key != x || j == y) = true := List.all_eq_true.mp gate _ pair
    simp only [name,bne_self_eq_false,Bool.false_or,beq_iff_eq] at hit
    exact ⟨_,_,raw,by rw [← hit]; exact mid,path⟩

theorem answer_drop {c first s m t l}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (edge : step Round.program s l = .ok m) (mid : m.pc = pcAt "判定")
    (path : Leg m t) (last : t.pc = pcAt "答题") :
    Finale.Answers.countLeft t < Finale.Answers.countLeft s := by
  have start := Reach.extend reach edge
  obtain ⟨u,_,post,pc,rest⟩ := Leg.advance verified init start path mid last (by decide)
    (by decide : ("判定","答题") ∈ onlyNext)
  have same := rest.halted pc (by decide)
  subst u
  have fewer := Finale.Answers.decline init start mid post pc
    (eligible_reach init (.extend start post) pc (by decide))
  rw [(Finale.Answers.selected (Invariant.reachable_layout init reach).1 edge mid).2] at fewer
  exact fewer

end Rule.Progress
