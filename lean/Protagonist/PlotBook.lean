import Protagonist.PlotFresh
import Rules.ProgressLedger

/-! 原始步的实账。进入 108 尚未新增公开密，在 108 之后至 111 之前
    同一待交键也可作证。这里不要求 reviewStep，不假定玩家会继续游玩。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def early := ["首队长","轮前","手下初区","字母","商议","复原"]
def posting := ["任意死时","任意死时尾","任意死时提交","任意死时再","任意完成"]

def AtSome (s : State) (names : List String) := ∃ j ∈ names, s.pc = pcAt j

def Posted (s : State) (stamp : V) :=
  stamp ∈ Invariant.items s.now "actDone" ∨
    (AtSome s posting ∧ s.now.lookup "pendingAct" = some stamp)

def book (s : State) : Ledger := fun l d k =>
  l < loopN s ∨ l = loopN s ∧ ¬ AtSome s early ∧
    ∃ day, k.date day = d ∧ Posted s (k.stamp day)

def stillHere (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump j => (!early.contains j || early.contains n.key ||
      (n.key == "分流" && (j == "商议" || j == "手下初区"))) &&
    (!posting.contains n.key || singleWrite n "actDone" conditionalAct ||
      (posting.contains j && stableField n "pendingAct"))
  | _ => !posting.contains n.key

def postingEdges (n : Node) : Bool :=
  (early.contains n.key || stableField n "actDone" || singleWrite n "actDone" appendAct ||
    singleWrite n "actDone" conditionalAct) &&
  n.effect.exits.all fun e => stillHere n (target e.2)

theorem posting_graph : Round.program.nodes.all postingEdges = true := by decide +kernel

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}
  {d : Nat} {k : Source}

theorem atSome_iff {a names} (x : s.pc = pcAt a) : AtSome s names ↔ a ∈ names := by
  constructor
  · rintro ⟨j,member,there⟩
    rw [same_pc (x.symm.trans there)]
    exact member
  · exact fun h => ⟨a,h,x⟩

theorem posting_edge (e : Transit s t l n env g out) : stillHere n.node (target out) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp posting_graph _ e.mem)).2
    (g,out) e.entry

theorem stage_kept (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s))
    (eq : loopN s = loopN t) (old : ¬ AtSome s early) : ¬ AtSome t early := by
  rintro ⟨j,atJ,addr⟩
  have check := posting_edge e
  rw [e.jump addr] at check
  have bad : n.node.key ∉ early := mt (atSome_iff e.pc).mpr old
  simp [stillHere,atJ,bad] at check
  obtain ⟨⟨src,dest⟩,_⟩ := check
  have target : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" :=
    dest.imp (fun h => addr.trans (congrArg pcAt h)) (fun h => addr.trans (congrArg pcAt h))
  have lt := (e.loop_advance full).2.2 (e.pc.trans (congrArg pcAt src)) target
  exact (Nat.ne_of_lt lt) eq

theorem paid_write (e : Transit s t l n env g out)
    {xs u} (old : HistoryAt s xs) (mark : s.now.lookup "pendingAct" = some u)
    (write : singleWrite n.node "actDone" conditionalAct = true)
    (ok : eval Round.program.library (view n.node.point s) (env ++ n.env)
      (no Round.pendingCorpse) = .ok (.b true)) :
    HistoryAt t (xs ++ [u]) := by
  obtain ⟨_,value,actual⟩ := e.write write
  obtain ⟨a,b⟩ := receipt_reads e.mem old mark
  rw [conditionalAct,Death.eval_cond ok,if_pos rfl,appendAct,E.cat,eval.eq_5,
    Flow.grantOne,E.one,eval.eq_4,field_now a,field_now b] at value
  cases value
  exact actual

theorem actFields (s : State) (full : Complete Round.program.schema (snapshot s)) :
    ∃ xs u, HistoryAt s xs ∧ s.now.lookup "pendingAct" = some u := by
  obtain ⟨_,look,typed⟩ := state_read full (t := seqT Round.stampT) (pt := 0)
    (key := "actDone") (by decide +kernel)
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  obtain ⟨u,mark,_⟩ := state_read full (t := Round.stampT) (pt := 0)
    (key := "pendingAct") (by decide +kernel)
  exact ⟨xs,u,look,mark⟩

theorem entries {xs} (h : HistoryAt s xs) : Invariant.items s.now "actDone" = xs := by
  unfold HistoryAt at h
  simp only [Invariant.items,h]

theorem paid_kept (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) (normal : ¬ AtSome s early) :
    Invariant.items s.now "actDone" ⊆ Invariant.items t.now "actDone" := by
  have shape := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp posting_graph _ e.mem)).1
  have current : n.node.key ∉ early := mt (atSome_iff e.pc).mpr normal
  simp only [Bool.or_eq_true,List.contains_iff_mem,current,false_or] at shape
  obtain ⟨xs,u,old,mark⟩ := actFields _ full
  rw [entries old]
  rcases shape with (hold|append)|conditional
  · rw [entries (s:=t) (xs:=xs) ((e.unchanged hold).trans old)]
    exact List.Subset.refl _
  · rw [entries (saved_receipt e old mark (.inl append))]
    exact List.subset_append_left _ _
  obtain ⟨_,value,actual⟩ := e.write conditional
  rcases or_cond value with ⟨test,_⟩|⟨_,same⟩
  · rw [entries (paid_write e old mark conditional test)]
    exact List.subset_append_left _ _
  rw [field_now (receipt_reads e.mem old mark).1] at same
  cases same
  rw [entries (s:=t) (xs:=xs) actual]
  exact List.Subset.refl _

theorem pending_paid (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s))
    (when : AtSome s posting) (mark : s.now.lookup "pendingAct" = some (k.stamp d)) :
    Posted t (k.stamp d) := by
  have shape := posting_edge e
  have current := (atSome_iff e.pc).mp when
  unfold stillHere at shape
  split at shape
  · rename_i j jump
    simp only [List.contains_iff_mem.mpr current,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true] at shape
    rcases shape.2 with written|⟨carry,same⟩
    · obtain ⟨xs,_,old,_⟩ := actFields _ full
      have active : eval Round.program.library (view n.node.point s) (env ++ n.env)
          (no Round.pendingCorpse) = .ok (.b true) := by
        simp [no,Round.pendingCorpse,E.eq,E.second,eval.eq_4,eval.eq_5,field_now
          (receipt_reads e.mem old mark).2,txt,E.key,eval.eq_1,Bind.bind,Except.bind,
          Unary.apply,Binary.apply,Pure.pure,Except.pure,Source.stamp,receipt]
      left
      rw [entries (paid_write e old mark written active)]
      simp
    · exact Or.inr ⟨⟨j,List.contains_iff_mem.mp carry,e.link jump⟩,(e.unchanged same).trans mark⟩
  · simp [current] at shape

/-- 整个原始状态图上，跨日不重置，复原清账前轮号已增长。 -/
theorem book_step (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) :
    ∀ i j x, book s i j x → book t i j x := by
  have le := (e.loop_advance full).1
  rintro i j x (prev | ⟨rfl,active,day,date,pay⟩)
  · exact Or.inl (Nat.lt_of_lt_of_le prev le)
  rcases Nat.lt_or_eq_of_le le with inc|eq
  · exact Or.inl inc
  refine Or.inr ⟨eq,stage_kept e full eq active,day,date,?_⟩
  rcases pay with old|⟨when,marked⟩
  · exact Or.inl (paid_kept e full active old)
  · exact pending_paid e full when marked

theorem book_fresh {a} (pc : s.pc = pcAt a) (outside : a ∉ posting)
    (unspent : Unspent s.now k d) :
    ¬ Recorded (book s) k (loopN s) d := by
  rintro (lt|⟨_,_,day,date,old|⟨pending,_⟩⟩)
  · exact Nat.lt_irrefl _ lt
  · exact unspent day date old
  · exact outside ((atSome_iff pc).mp pending)

end Joint.Plot
