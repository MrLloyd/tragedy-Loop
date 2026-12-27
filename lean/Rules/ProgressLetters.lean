import Rules.ProgressCalendar
import Rules.AgreeExit

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def Texts (xs : List String) := V.many .seq Casting.textT (xs.map (V.key "文本"))
def Latin (xs : List String) := xs = [] ∨ xs ∈ Finale.orders.map Prod.snd

theorem assignment {lib s env out}
    (run : eval lib s env Finale.drawAssignment = .ok out) :
    ∃ xs, out = Texts xs ∧ Latin xs := by
  rw [Finale.drawAssignment,lookup,eval.eq_8,Finale.orderRows,eval.eq_1,E.empty,eval.eq_1] at run
  refine Agree.accumulates (fun a => ∃ xs, a = Texts xs ∧ Latin xs)
    ⟨[],rfl,.inl rfl⟩ run ?_
  intro u x v m ih step
  obtain ⟨⟨name,xs⟩,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,test⟩ := cond_bit step
  rw [Death.eval_cond test] at step
  cases b
  · simp [Casting.v,eval.eq_2,List.lookup_cons,need] at step
    exact step ▸ ih
  · simp [E.second,Casting.v,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply] at step
    exact ⟨xs,step.symm,.inr (List.mem_map.mpr ⟨(name,xs),mem,rfl⟩)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem letters_write {s env value}
    (run : eval Round.program.library s env (.call "LL.分配" Flow.x) = .ok value) :
    ∃ xs, value = Texts xs ∧ Latin xs := by
  have link : Linked Round.program.library "LL.分配" "抽取" Finale.drawAssignment :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨d,tail,site,_,body⟩ := link
  rw [eval.eq_9,site] at run
  obtain ⟨a,_,h⟩ := ok_bind run
  apply assignment (lib := tail) (s := s) (env := [(d.arg,a)])
  rw [← body]
  exact h

def ModuleLL (r : Row) := r.lookup "m" = some (.key "模组" "LL")
def GoodLetters (s : State) :=
  (s.pc = pcAt "字母" → ModuleLL s.now) ∧
  ∃ xs, s.now.lookup "letters" = some (Texts xs) ∧ Latin xs ∧ (xs ≠ [] → ModuleLL s.now)

theorem lookup_missing {r : Row} {k} (miss : k ∉ r.map Prod.fst) : r.lookup k = none := by
  induction r with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨name,u⟩ := v
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    have no : (k == name) = false := by simp [miss.1]
    simp [List.lookup_cons,no,ih miss.2]

theorem first_letters {c first} (init : Flow.beginGame Round.program Round.extra c = .ok first) :
    GoodLetters first := by
  have pc := (Finale.initial_control init).2
  refine ⟨fun h => False.elim ((by decide : pcAt "首队长" ≠ pcAt "字母") (pc.symm.trans h)),
    [],?_,.inl rfl,fun h => False.elim (h rfl)⟩
  unfold Flow.beginGame at init
  obtain ⟨r,legal,j⟩ := ok_bind init
  obtain ⟨_,_,j⟩ := ok_bind j
  obtain ⟨s,step,j⟩ := ok_bind j
  cases j
  have keep := (install_frame step).2.2 "letters" (.inr (by decide +kernel))
  have shape := (Bool.and_eq_true_iff.mp ((Casting.legal_iff c r).mp legal).2.1).1
  have missing : "letters" ∉ r.map Prod.fst := by
    have absent : "letters" ∉ Casting.layout.map Prod.fst := by decide
    rw [← beq_iff_eq.mp shape] at absent
    simpa [Function.comp_def] using absent
  change s.now.lookup "letters" = _
  rw [keep]
  simp only [List.lookup_append,lookup_missing missing]
  rfl

def passLetter : E → Bool
  | .cond g h (.lit (.b false)) => sameE g (moduleIs "LL") || sameE h Flow.needDraw
  | _ => false

def letterArc (n : Node) (g : E) : Target → Bool
  | .jump k => k != "字母" ||
      (passLetter g && grant Round.program.schema n.point .now "m" == some scopeT)
  | .done => true
  | .nested => false

def protectsLetters (n : Node) :=
  (!((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "letters" ||
    (n.key == "字母" && Agree.containsWrite n.effect.patch "letters" (.call "LL.分配" Flow.x))) &&
  n.effect.exits.all (fun e => letterArc n e.1 (target e.2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem letter_graph : Round.program.nodes.all protectsLetters = true := by decide +kernel

theorem landed_at {lib snap env out k}
    (flat : target out ≠ .nested)
    (land : Machine.transfer lib snap env [] out = .ok (pcAt k)) : target out = .jump k := by
  match out with
  | .push (.unit ⟨_,[]⟩) => cases land; rfl
  | .endGame _ =>
    rw [Machine.transfer] at land
    obtain ⟨_,_,h⟩ := ok_bind land
    obtain ⟨g,_,h⟩ := ok_bind h
    cases g <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => exact False.elim (flat rfl)

theorem landed_guard {lib s env g} (shape : passLetter g = true)
    (active : eval lib s env g = .ok (.b true)) : ModuleLL s.now := by
  unfold passLetter at shape
  split at shape
  · have moduleEq : eval lib s env (moduleIs "LL") = .ok (.b true) := by
      obtain ⟨first,next⟩ := checked_both active
      rcases Bool.or_eq_true_iff.mp shape with eq|eq
      · rw [sameE_eq eq] at first; exact first
      · rw [sameE_eq eq,Flow.needDraw] at next
        exact (checked_both next).1
    obtain ⟨_,m,e⟩ := equal_values moduleEq
    rw [E.key,eval.eq_1] at e
    cases e
    rw [f,eval.eq_3,readAt] at m
    unfold ModuleLL
    cases h : s.now.lookup "m" <;> rw [h] at m
    · contradiction
    · cases m; rfl
  · contradiction


theorem after_letters {s l t k}
    (pc : s.pc = pcAt k) (old : GoodLetters s) (edge : step Round.program s l = .ok t) :
    GoodLetters t := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨fr,here,m,key,_,_⟩ := normalized_offer norm
  rw [pc] at here
  unfold pcAt at here
  have oldKey := Control.Work.run.inj (Control.Cursor.live.inj here).1
  rw [← oldKey] at key
  change n.node.key = k at key
  have frozen := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "m" (by decide)) edge
  have module : ModuleLL t.now ↔ ModuleLL s.now := by simp only [ModuleLL,frozen]
  obtain ⟨protection,arcs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp letter_graph n.node m)
  obtain ⟨env,g,out,bind,mem,guardHit,land⟩ := Agree.taken_exit run
  constructor
  · intro draw
    rw [draw,← (Control.Cursor.live.inj here).2] at land
    have arc : (⟨n.node.key,prompt n.node.offer,target out⟩ : Arc) ∈ Finale.roundGraph :=
      List.mem_flatMap.mpr ⟨n.node,m,List.mem_map.mpr ⟨(g,out),mem,rfl⟩⟩
    have targetEq := landed_at (Finale.round_flat _ arc) land
    have data : letterArc n.node g (target out) = true := List.all_eq_true.mp arcs (g,out) mem
    rw [targetEq] at data
    simp only [letterArc,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at data
    have observed := landed_guard data.1 guardHit
    apply module.mpr
    simpa only [ModuleLL,restrict,visible_lookup data.2,snapshot] using observed
  · rcases Bool.or_eq_true_iff.mp protection with kept|changed
    · have fixed : "letters" ∉ (n.node.effect.pre ++ n.node.effect.patch).map Prod.fst := by
        intro h
        rw [List.contains_iff_mem.mpr h] at kept
        contradiction
      obtain ⟨xs,e,latin,fromLL⟩ := old.2
      exact ⟨_,(untouched run fixed).trans e,latin,fun ne => module.mpr (fromLL ne)⟩
    · obtain ⟨name,has⟩ := Bool.and_eq_true_iff.mp changed
      have draw := old.1 (by rw [pc,← key,beq_iff_eq.mp name])
      obtain ⟨_,_,_,_,_,e,seen⟩ := commit_lookup run bind (Agree.containsWrite_mem has)
      obtain ⟨xs,rfl,latin⟩ := letters_write e
      exact ⟨xs,seen,latin,fun _ => module.mpr draw⟩

theorem reachable_letters {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : GoodLetters s := by
  induction reachable with
  | initial => exact first_letters init
  | extend prior edge good =>
    rcases (Finale.round_prefix init prior).2 with ⟨k,pc⟩|⟨w,ws,done⟩
    · exact after_letters pc good edge
    · obtain ⟨_,norm,_,_⟩ := edge_iff.mp edge
      obtain ⟨_,p,_⟩ := normalized_offer norm
      rw [done] at p
      contradiction

theorem letters_H {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Invariant.Letters s.now := by
  obtain ⟨xs,h,latin,fromLL⟩ := (reachable_letters init reachable).2
  simp only [Invariant.Letters,Invariant.items,h,Texts]
  by_cases zero : xs = []
  · left; simp [zero]
  right
  refine ⟨fromLL zero,?_⟩
  have mem := latin.resolve_left zero
  have all : (Finale.orders.map Prod.snd).all
    (fun x => decide (x.Perm ["A","B","C"])) = true := by decide +kernel
  exact List.Perm.map _ (of_decide_eq_true (List.all_eq_true.mp all _ mem))

end Rule.Progress
