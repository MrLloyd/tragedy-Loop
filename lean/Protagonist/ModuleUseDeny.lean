import Protagonist.ModuleUsePositive

/-! 拒绝公告只能来自 201 的实际选择或自动拒绝，两者都排除仅含接受的域。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
def auto := Friendly.Evidence.slot 3
def manual := Friendly.Evidence.slot 4

theorem reply_nodes (read : n.node ∈ Round.program.nodes) (point : n.node.point = 201) :
    n.node = auto ∨ n.node = manual := by
  have hit : n.node ∈ Round.program.nodes.filter (·.point == 201) :=
    List.mem_filter.mpr ⟨read,beq_iff_eq.mpr point⟩
  change n.node ∈ [auto,manual] at hit
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hit

def Declined (snap : Snapshot) (env : Row) (deny : E) (args : List String) :=
  eval Round.program.library snap env deny = .ok (.b true) ∧
    ∃ vs, eval Round.program.library snap env (Deal.fields [Deal.text Friendly.actor]) = .ok vs ∧
      Machine.keys "文本" vs = .ok args

theorem reply_text {y z : V} {args : List String} {deny}
    (run : eval Round.program.library snap env (announceResponse deny) = .ok raw)
    (hit : Has (.pair y (.pair (.key "文本" "拒绝") z)) raw)
    (decoded : Machine.keys "文本" z = .ok args) : Declined snap env deny args := by
  rcases Rule.Progress.or_cond run with ⟨yes,out⟩|⟨_,other⟩
  · exact ⟨yes,_,(one_message out hit).2.2,decoded⟩
  · exact False.elim (no_message other hit)

theorem deny_raw (read : FromStep s n l ms env (snapshot s) raw old post wire)
    (point : n.node.point = 201) (inside : m ∈ old) (kind : m.kind = "拒绝") :
    (n.node = auto ∧ Declined (Source.view (snapshot s)) env autoNo m.args) ∨
      (n.node = manual ∧ Declined (Source.view (snapshot s)) env declined m.args) := by
  obtain ⟨_,_,hit,_,decoded⟩ := Tagged.message read.decoded inside
  rw [kind] at hit
  have run := read.read
  rw [actual_view read.node] at run
  rcases reply_nodes read.node point with node|node <;> rw [node] at run
  · exact .inl ⟨node,reply_text run hit decoded⟩
  · change eval _ _ _ ((Round.choice History.author (Deal.fields [Flow.x.first])).cat
        (announceResponse declined)) = _ at run
    rcases Agree.from_cat run hit with ⟨_,choice,member⟩|⟨_,reply,member⟩
    · exact False.elim ((by decide : "选择" ≠ "拒绝") (one_message choice member).1)
    · exact .inr ⟨node,reply_text reply member decoded⟩

theorem denied_only (init : Start q (d.json seed g) root)
    {v : Joint.View} {after : State}
    (read : ReadAt root t v.seat u s after n l ms env (snapshot s) raw old post wire m)
    (point : n.node.point = 201) (kind : u.kind = "拒绝")
    (opts : eval Round.program.library (Source.view (snapshot s)) [] Gift.opts = .ok Gift.accepted) :
    False := by
  rcases deny_raw read.origin point read.inside (read.name.trans kind) with
    ⟨_,deny,_⟩|⟨node,_⟩
  · have seen : eval Round.program.library (Source.view (snapshot s)) env Gift.opts = .ok Gift.accepted := by
      simp only [Gift.opts,expr,E.b,eval.eq_9,eval.eq_1] at opts ⊢
      exact opts
    have neq : eval Round.program.library (Source.view (snapshot s)) env autoNo = .ok (.b false) := by
      simp only [autoNo,E.eq,E.first,Casting.get,nth,eval.eq_5,eval.eq_4,seen,E.n,eval.eq_1,
        Round.act,E.pair,txt,E.key,Round.args0,E.empty,Bind.bind,Except.bind,Pure.pure,Except.pure]
      simp [Gift.accepted,stopV,Binary.apply,Unary.apply]
    rw [neq] at deny; cases deny
  · obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
    have guard := tr.active
    rw [Rule.Progress.view,actual_view tr.mem,node] at guard
    change eval _ _ _ (no Gift.forced) = _ at guard
    have neq : eval Round.program.library (Source.view (snapshot s)) [] (no Gift.forced) = .ok (.b false) := by
      simp only [no,Gift.forced,E.eq,E.size,eval.eq_4,eval.eq_5,opts,E.n,eval.eq_1,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
      simp [Gift.accepted,stopV,Binary.apply,Unary.apply]
    rw [neq] at guard; cases guard

end Joint.ModuleSupport.Notice.Use
