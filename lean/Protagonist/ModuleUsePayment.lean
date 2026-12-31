import Protagonist.ModuleUseExpenses

/-! 用 202 号的真实声明、授权参数和三项写入确定到 203 时的请求。
    没有消耗者时不在账面补虚构请求。 -/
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


open Rule.Ledger
variable {key : Key} {z later ps : V}

def Payment (key : Key) (xs : List Count) :=
  xs = [] ∨ key = ("临时工？",1) ∧ ∃ b ∈ Deal.characterNames, xs = [((b,"友"),2)]

theorem payment {b : Ledger.Pool}
    (scope : Ledger.Scope snap.now) (roster : Roster snap) (link : ListLink lib)
    (use : eval lib snap env Friendly.active = .ok ((holder key).pair (z.pair (later.pair ps))))
    (yes : key ∈ reporters)
    (legal : Legal (Invariant.entities snap.now) b.old key ps)
    (got : eval lib snap env gains = .ok raw) :
    ∃ xs, raw = Ledger.cells xs ∧ Payment key xs := by
  have tag : eval lib snap env Friendly.active.first = .ok (holder key) := by
    rw [E.first,eval.eq_4,use]; rfl
  rcases gain_only yes tag got with no|⟨rfl,plus⟩
  · exact ⟨[],no,.inl rfl⟩
  obtain ⟨b,mem,read⟩ := first_card roster link scope use (legal.1 (by decide))
  obtain ⟨a,inside,same⟩ := scope.crew.listed _ mem
  cases same
  rw [Stock.add,Stock.value,E.one,eval.eq_4,E.pair,eval.eq_5,E.pair,eval.eq_5,read] at plus
  simp only [Deal.token,E.key,E.n,eval.eq_1] at plus
  cases plus
  exact ⟨[((b,"友"),2)],rfl,.inr ⟨rfl,b,inside,rfl⟩⟩

theorem requests_at {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "友好提交")
    (stamp : Stamped (Source.view (snapshot s)) key z later ps)
    (yes : key ∈ reporters) :
    s.now.lookup "moves" = some (.many .seq Deal.locT []) ∧
    ∃ xs ys, Ledger.Reads (Source.view (snapshot s)) ⟨xs,[],ys⟩ ∧
      Good (Invariant.entityPlaces s.now) xs ∧ Payment key ys := by
  have stock := reachable_stock init pre
  have scope : ∀ t, Reach Round.program root t → Ledger.Scope t.now :=
    fun t h => active_scope init h (Position.reachable_position init h)
  cases pre with
  | initial => rw [initial_pc init] at pc; contradiction
  | @extend p s l prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    have node := incoming_of e pc
    rw [Friendly.Evidence.issued,List.mem_singleton] at node
    have start := e.pc
    rw [node] at start
    obtain ⟨xs,old,good⟩ := stock
    have unchanged := (e.unchanged (k := "tokens") (by rw [node];decide +kernel)).symm.trans old
    have full := (Invariant.reachable_layout init prior).1
    have valid := accepted_use Invariant.installed_verify init prior scope start unchanged
    obtain ⟨k,z',later',ps',use,legal⟩ :=
      extract_approved (lib := grantsLib) (env := unitEnv) valid full
    have permit : grant Round.program.schema 202 .now "activeUse" = some (.opt useT) := by decide +kernel
    have access : (Source.view (snapshot s)).now.lookup "activeUse" = s.now.lookup "activeUse" :=
      Rule.Progress.window (s:=s) (pt:=310) (t:=.opt useT) (by decide +kernel)
    have former : Stamped (atPoint p 202) key z later ps :=
      (Rule.Progress.window permit).trans ((e.unchanged (by rw [node];decide +kernel)).symm.trans
        (access.symm.trans stamp))
    have eq := Except.ok.inj (use.symm.trans former.active)
    obtain ⟨⟨f,u⟩,h⟩ := V.pair.inj eq |>.imp_left V.pair.inj
    have same : k = key := Prod.ext (V.key.inj f).2 (V.n.inj u)
    subst k
    have ro : grant Round.program.schema 202 .now "roster" = some (.many .seq castT) := by decide +kernel
    obtain ⟨view,roster⟩ := roster_live (scope _ prior) full ro (by decide +kernel) (by decide +kernel)
    have link : ListLink grantsLib := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩
    have crew : (atPoint p 202).now.lookup "roster" = p.now.lookup "roster" := visible_lookup ro _
    rw [← entities_same crew] at legal
    obtain ⟨_,earned,installed⟩ := e.write (k := "adds") (x := expr "G7.增加")
      (by rw [node]; decide +kernel)
    obtain ⟨_,used,paid⟩ := e.write (k := "removes") (x := expr "G7.扣除")
      (by rw [node]; decide +kernel)
    obtain ⟨_,move,moved⟩ := e.write (k := "moves") (x := expr "G7.移动")
      (by rw [node]; decide +kernel)
    rw [Rule.Progress.unit_call (body := gains) ⟨_,_,rfl,rfl,rfl⟩,node] at earned
    rw [Rule.Progress.unit_call (body := deductions) ⟨_,_,rfl,rfl,rfl⟩,node] at used
    rw [Rule.Progress.unit_call (body := Friendly.movement) ⟨_,_,rfl,rfl,rfl⟩,node] at move
    have tag (lib : Library) : eval lib (atPoint p 202) unitEnv Friendly.active.first = .ok (holder key) := by
      rw [E.first,eval.eq_4,former.active];rfl
    rw [movement_free yes (tag _) move] at moved
    rw [cost_free yes (tag _) used] at paid
    obtain ⟨ys,val,amount⟩ := payment (b:=⟨xs,[],[]⟩) view roster link use yes legal earned
    rw [val] at installed
    refine ⟨moved,xs,ys,⟨?_,?_,?_⟩,good,amount⟩
    · exact (Rule.Progress.window (s:=s) (pt:=310) (t:=Stock.submitT) (by decide +kernel)).trans old
    · exact (Rule.Progress.window (s:=s) (pt:=310) (t:=Stock.submitT) (by decide +kernel)).trans paid
    · exact (Rule.Progress.window (s:=s) (pt:=310) (t:=Stock.submitT) (by decide +kernel)).trans installed

end Joint.ModuleSupport.Notice.Use
