import Protagonist.CastMaster

/-! 从成功原步验证通往五任意的每条路径均已重装身份。首盘直接决战
    和准备时重写初始身份无须满足重装断言，实际图不允许返回五任意。 -/
namespace Joint.CastStage
open Rule Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Event.Evidence SlotRelation Plot
open Rule.Casting hiding card
set_option maxRecDepth 25000
set_option maxHeartbeats 420000

def beforeReset := ["首队长","轮前","手下初区","字母","商议","复原","决战准备","答题","判定"]

def rewrites (n : Node) := n.point == 6 &&
  Agree.containsWrite n.effect.pre "roleMap" (expr "G5.重装") &&
  !(n.effect.patch.map Prod.fst).contains "roleMap"

def gateway (n : Node) (out : Machine.Exit) :=
  match target out with
  | .jump k => beforeReset.contains k || rewrites n ||
      (!beforeReset.contains n.key && stableField n "roleMap")
  | _ => true

theorem paths : Round.program.nodes.all (fun n =>
    n.effect.exits.all fun e => gateway n e.2) = true := by decide +kernel

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {o : Option String}
    {q : Query} {root t : State}

theorem six_fields (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (fs : s.m = "FS") :
    Written (view 6 t) g d := by
  have stable := @configured _ _ _ _ _ _ _ _ dec init reach
  constructor
  · rw [window (t := seqT castT) (by decide +kernel)]
    exact stable (k := "roster") (by decide)
  · rw [window (t := .opt cardT) (by decide +kernel)]
    exact stable (k := "extra.copy") (by decide)
  · rw [window (t := .key "模组") (by decide +kernel),stable (k := "m") (by decide),← fs]
    rfl

theorem OwnerAt.reached (h : OwnerAt s g d cap i o) (init : Start q (d.json s g) root)
    (verified : verify Round.program = .ok ()) (fs : s.m = "FS")
    (reach : Reach Round.program root t) {j : String}
    (pc : t.pc = pcAt j) (outside : j ∉ beforeReset) :
    FacesAt (assignedChoice g d o) t.now := by
  induction reach generalizing j with
  | initial =>
    have name := same_pc (pc.symm.trans (Finale.initial_control init.1).2)
    exact False.elim (outside (name.symm ▸ (by decide : "首队长" ∈ beforeReset)))
  | @extend u v l old step ih =>
    obtain ⟨n,env,guard,out,tr⟩ := transit verified init.1 old step
    have shape : gateway n.node out = true :=
      List.all_eq_true.mp (List.all_eq_true.mp paths _ tr.mem) (guard,out) tr.entry
    simp only [gateway,tr.jump pc,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',List.contains_iff_mem,Bool.eq_false_iff,outside,false_or] at shape
    rcases shape with reset|⟨unblocked,stayed⟩
    · simp only [rewrites,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,
        List.contains_iff_mem] at reset
      obtain ⟨⟨pt,w⟩,no⟩ := reset
      obtain ⟨e,r,run,read⟩ := pre_lookup tr.run (Agree.containsWrite_mem w) (by simpa using no)
      rw [pt] at run
      intro a x m
      rw [Invariant.items,read] at m
      apply h.reset (six_fields h.dec init old fs) run
      cases r <;> first | exact ⟨_,_,_,rfl,m⟩ | exact (List.not_mem_nil m).elim
    · rw [FacesAt,Invariant.items,tr.unchanged stayed]
      exact ih tr.pc (by simpa using unblocked)

theorem OwnerAt.in_game (h : OwnerAt s g d cap i o) (init : Start q (d.json s g) root)
    (verified : verify Round.program = .ok ()) (fs : s.m = "FS")
    (sel : selectedFS g.p) (reach : Reach Round.program root t) (pc : t.pc = pcAt "五任意") :
    AssignmentAt (assignedChoice g d o) (view 0 t) := by
  have faces := h.reached init verified fs reach pc (by decide)
  have here : FacesAt (assignedChoice g d o) (view 0 t).now := by
    unfold FacesAt
    rw [Invariant.items,window (t := seqT ordT) (by decide +kernel)]
    exact faces
  exact ⟨(fs_config h.dec init reach fs sel).2,fun _ _ _ _ _ _ => master_actor here⟩

end Joint.CastStage
