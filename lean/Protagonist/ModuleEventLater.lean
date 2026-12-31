import Protagonist.ModuleEventNet
import Protagonist.ModuleEventHero
import Protagonist.ModuleIncidentBody

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 312 与 317 均可能写实物，但只有不安扣除。跟踪同一步预写和前一
    步预备两种来源，剩余普通阶段和尾部单独检查。 -/
open Rule.Death Delta
variable {j : Lean.Json} {p p' : Panel}

def wizard := Casting.expr "MZ.I13/死时"
def preparedKeys := (List.range Event.stageCount).map fun j => Event.address "七死时" j ++ "提交"
def laterCharge (n : Node) := n.point != 312 && n.point != 317 ||
    ((!((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "tokens") ||
      (prior n "tokens" && Source.has n "tokens" (Casting.expr "G3.收支") &&
       ((n.point == 312 && containsWrite n.effect.pre "removes" wizard) ||
        (prior n "removes" &&
         ((n.point == 312 && preparedKeys.contains n.key) ||
           (n.point == 317 && n.key == "七愚者"))))))

def leadsToCharge (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    (!preparedKeys.contains k ||
      (n.effect.pre.isEmpty && Source.has n "removes" wizard && n.point == 312)) &&
    (k != "七愚者" ||
      (n.effect.pre.isEmpty && Source.has n "removes" Event.foolRemove && n.point == 316))
  | _ => true

theorem later_checked : Round.program.nodes.all laterCharge = true ∧
    Round.program.nodes.all (fun n =>
      n.effect.exits.all (fun x => leadsToCharge n (target x.2))) = true := by decide +kernel

def costFormula (i : Nat) := if i = 312 then wizard else Event.foolRemove

structure OnDebit (root t : State) (pt : Nat) (snap : Snapshot) (env : Row) (out : V) : Prop where
  earlier : ∃ s, Reach Round.program root s ∧ snap = Source.view (snapshot s) ∧
    (s = t ∧ pt = 312 ∨ ∃ n l ms, ActualStep s t n l ms ∧
      n.node.point = (if pt = 312 then 312 else 316))
  cost : eval Round.program.library snap env (costFormula pt) = .ok out

theorem earlier_cost (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt n.node.key)
    (matchKey : n.node.point = 312 ∧ n.node.key ∈ preparedKeys ∨
      n.node.point = 317 ∧ n.node.key = "七愚者") :
    ∃ snap env out, OnDebit root t n.node.point snap env out ∧ t.now.lookup "removes" = some out := by
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init).2.symm.trans pc)
    rw [← bad] at matchKey
    rcases matchKey with ⟨_,m⟩|⟨_,m⟩
    · exact False.elim ((by decide +kernel : "首队长" ∉ preparedKeys) m)
    · contradiction
  | @extend s t l prev edge =>
    obtain ⟨m,ms,act⟩ := advance_step edge
    obtain ⟨_,_,_,tr⟩ := act.transit init prev
    have checked := List.all_eq_true.mp (List.all_eq_true.mp later_checked.2 _ tr.mem) _ tr.entry
    rw [tr.jump pc,leadsToCharge] at checked
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      bne_iff_ne,List.contains_iff_mem,List.isEmpty_iff,beq_iff_eq] at checked
    have ok : m.node.effect.pre = [] ∧ Source.has m.node "removes" (costFormula n.node.point) = true ∧
        m.node.point = (if n.node.point = 312 then 312 else 316) := by
      rcases matchKey with ⟨pt,mem⟩|⟨pt,key⟩
      · obtain ⟨⟨a,b⟩,c⟩ := checked.1.resolve_left (fun h => h (List.contains_iff_mem.mpr mem))
        rw [pt];exact ⟨a,b,c⟩
      · obtain ⟨⟨a,b⟩,c⟩ := checked.2.resolve_left (fun h => h key)
        rw [pt];exact ⟨a,b,c⟩
    obtain ⟨env,mid,_,_,_,_,h⟩ := from_step init prev act.norm act.lab act.sent
    obtain ⟨_,pre,put⟩ := h.before
    rw [ok.1] at pre
    cases pre;cases put
    obtain ⟨_,read,write⟩ := Delta.patch_at h act.ran (containsWrite_mem ok.2.1)
    exact ⟨_,_,_,⟨⟨s,prev,rfl,.inr ⟨_,_,_,act,ok.2.2⟩⟩,read⟩,write⟩

open Rule.Ledger

def posts (n : Node) := ((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "tokens"

theorem from_debit (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (h : FromStep t n l ms env mid raw old post wire)
    (pt : n.node.point = 312 ∨ n.node.point = 317) (paid : posts n.node = true) :
    prior n.node "tokens" = true ∧ ("tokens",Casting.expr "G3.收支") ∈ n.node.effect.patch ∧
    ∃ pool snap en, Ledger.Reads (Source.view mid) pool ∧
      OnDebit root t n.node.point snap en (Ledger.cells pool.minus) := by
  obtain ⟨_,_,_,tr⟩ := act.transit init reach
  have checked := List.all_eq_true.mp later_checked.1 _ tr.mem
  unfold posts at paid
  simp only [laterCharge,paid,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    bne_iff_ne,beq_iff_eq,List.contains_iff_mem] at checked
  obtain ⟨⟨tk,atSlot⟩,either⟩ := checked.resolve_left (by omega)
  obtain ⟨_,_,install⟩ := h.before
  have full := install_complete (Invariant.reachable_layout init reach).1 install
  obtain ⟨old,o⟩ := Ledger.load full tokenAccess.1
  obtain ⟨plus,a⟩ := Ledger.load full tokenAccess.2.1
  obtain ⟨minus,m⟩ := Ledger.load full tokenAccess.2.2
  refine ⟨tk,containsWrite_mem atSlot,⟨old,minus,plus⟩,?_⟩
  rw [Source.view,restrict,visible_lookup tokenAccess.2.2] at m
  rcases either with ⟨point,ready⟩|⟨frame,key⟩
  · obtain ⟨_,read,store⟩ := h.pre_read ready
    rw [m] at store; cases store
    exact ⟨_,_,⟨o,(visible_lookup tokenAccess.2.2 _).trans m,a⟩,
      ⟨⟨t,reach,rfl,.inl ⟨rfl,point⟩⟩,by rw [point];exact read⟩⟩
  · obtain ⟨_,_,_,debit,given⟩ := earlier_cost (n:=n) init reach tr.pc key
    rw [← h.frame frame,m] at given
    cases given
    exact ⟨_,_,⟨o,(visible_lookup tokenAccess.2.2 _).trans m,a⟩,debit⟩

open Rule.Space
def panicLeaf (e : E) (ds : List Way) := ds.isEmpty && sameE e (token "不安")
def PanicOnly := InPath (fun x => x = V.key "种类" "不安") [.each,.left,.right]

theorem panic_plain {e : E} (tag : Rule.Source.inspect panicLeaf e [.each,.left,.right] = true)
    (read : eval lib snap env e = .ok out) : PanicOnly out := by
  apply inspect_ok (valid := fun _ => True) _ _ tag trivial read
  · intros;trivial
  · intro env _ e path good val run
    simp only [panicLeaf,Bool.and_eq_true,List.isEmpty_iff] at good
    rw [good.1]
    rw [sameE_eq good.2,token,E.key,eval.eq_1] at run
    cases run;rfl

theorem OnDebit.panic {pt : Nat} {xs : List Ledger.Count}
    (h : OnDebit root t pt snap env (Ledger.cells xs)) : Ledger.noGuards xs := by
  have read := h.cost
  have all : PanicOnly (Ledger.cells xs) := by
    unfold costFormula at read
    split at read
    · rw [wizard,unit_call (body:=Dusk.triggerRemoves) ⟨_,_,rfl,rfl,rfl⟩] at read
      exact panic_plain (by decide +kernel) read
    · exact panic_plain (by decide +kernel) read
  intro z
  apply Ledger.absent
  intro member
  obtain ⟨⟨_,w⟩,m,eq⟩ := List.mem_map.mp member
  simp only at eq
  subst_vars
  have bad : V.key "种类" "护" = V.key "种类" "不安" :=
    all _ ⟨_,_,_,rfl,List.mem_map_of_mem (f:=Ledger.row) m⟩ _ _ rfl _ _ rfl
  exact (by simp : V.key "种类" "护" ≠ V.key "种类" "不安") bad

end Joint.ModuleSupport.Origin.Track
