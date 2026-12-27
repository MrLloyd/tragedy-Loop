import Rules.ProgressLabel
import Rules.ProgressTail

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem from_menu {p s n who source} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (offer : n.offer = .select who source)
    (every : ∀ u x, eval p.library (restrict p.schema n.point (snapshot s)) [] source = .ok u →
      Has x u → (∀ g out, (g,out) ∈ n.effect.exits →
        Returns (eval p.library (restrict p.schema n.point (snapshot s)) [("输入",x)] g) .bit) →
      ExitReady p s n [("输入",x)] []) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  intro m d b h
  obtain ⟨_,_,_,offerEq,admit⟩ := offer_total checked full []
  rw [h] at offerEq
  cases offerEq
  rw [offer,bindOffer] at h
  obtain ⟨_,_,k⟩ := ok_bind h
  obtain ⟨_,_,k⟩ := ok_bind k
  obtain ⟨_,e,k⟩ := ok_bind k
  split at k <;> try contradiction
  cases k
  intro row hrow extra bound
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨_,eq,fit⟩ := admit _ hrow
  rw [eq] at bound
  cases bound
  cases eq
  exact every _ x e ⟨_,_,_,rfl,hx⟩ (fun g out rg =>
    exit_evaluation checked full (fit []) rg)

def tagExpr (tag : String) := Flow.x.first.eq (txt tag)

theorem tag_value {lib s k x} (seen : Labelled k x) (tag : String) :
    eval lib s [("输入",x)] (tagExpr tag) = .ok (.b (k == tag)) := by
  obtain ⟨args,rfl⟩ := seen
  by_cases e : k = tag <;>
    simp [tagExpr,Flow.x,E.first,E.eq,txt,E.key,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
      List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,e]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem split_if_end {lib s env gate h} (bit : Returns (eval lib s env (both gate h)) .bit)
    (b : Bool) (test : eval lib s env gate = .ok (.b b)) :
    ∃ yesNo, yes (eval lib s env (both gate h)) = (b && yesNo) ∧
      yes (eval lib s env (both gate (no h))) = (b && !yesNo) := by
  unfold both at bit ⊢
  rw [Death.eval_cond test] at bit
  rw [Death.eval_cond test,Death.eval_cond test]
  cases b
  · exact ⟨false,by simp [yes,E.b,eval.eq_1,Pure.pure,Except.pure]⟩
  · change Returns (eval lib s env h) .bit at bit
    obtain ⟨e,v⟩ := bit_value bit
    have neg := Event.Evidence.flip_exact (b := no h) (.inr rfl) v
    exact ⟨e,by cases e <;> simp [yes,v,neg]⟩

theorem five_options {s n g a b c d} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (mem : n ∈ Round.program.nodes)
    (offer : n.offer = .select History.author
      (Round.endOption.cat (Round.actMenu.cat Friendly.fiveMenu)))
    (es : n.effect.exits = [(tagExpr "能力",.push a),(tagExpr "友好",.push b),
      (both (tagExpr "结束") g,.push c),(both (tagExpr "结束") (no g),.push d)]) :
    Connections Round.program s n := by
  apply from_menu verified full mem offer
  intro u x run hx bits
  rw [es] at bits
  have bit := bits _ (.push c) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨k,seen,subset⟩ : ∃ k, Labelled k x ∧ k ∈ ["结束","能力","友好"] := by
    rcases five_label run hx with l|l|l
    · exact ⟨_,l,by simp⟩
    · exact ⟨_,l,by simp⟩
    · exact ⟨_,l,by simp⟩
  obtain ⟨y,yesEnd,noEnd⟩ := split_if_end bit _ (tag_value seen "结束")
  unfold ExitReady exits
  rw [es]
  simp only [List.filter_cons,List.filter_nil,yesEnd,noEnd,tag_value seen]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at subset
  rcases subset with rfl|rfl|rfl <;> cases y <;> exact ⟨_,_,rfl,trivial⟩

theorem nine_options {s n g a b c} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (mem : n ∈ Round.program.nodes)
    (offer : n.offer = .select History.author (Round.endOption.cat Round.actMenu))
    (es : n.effect.exits = [(tagExpr "能力",.push a),
      (both (tagExpr "结束") g,.push b),(both (tagExpr "结束") (no g),.push c)]) :
    Connections Round.program s n := by
  apply from_menu verified full mem offer
  intro u x run hx bits
  rw [es] at bits
  have bit := bits _ (.push b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨k,seen,subset⟩ : ∃ k, Labelled k x ∧ k ∈ ["结束","能力"] := by
    rcases nine_label run hx with l|l
    · exact ⟨_,l,by simp⟩
    · exact ⟨_,l,by simp⟩
  obtain ⟨y,yesEnd,noEnd⟩ := split_if_end bit _ (tag_value seen "结束")
  unfold ExitReady exits
  rw [es]
  simp only [List.filter_cons,List.filter_nil,yesEnd,noEnd,tag_value seen]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at subset
  rcases subset with rfl|rfl <;> cases y <;> exact ⟨_,_,rfl,trivial⟩


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 20000 in
theorem optional_progress {s k} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt k)
    (key : k = "五任意" ∨ k = "九任意") : Safety.Progress Round.program s := by
  rcases key with rfl|rfl
  · let n := row "五任意" 0
    have only : rows "五任意" = [n] := rfl
    apply by_node verified full pc (decided_single only rfl)
    · intro z hz on
      have mem := listed hz on
      rw [only,List.mem_singleton] at mem
      subst z
      exact straight_usable rfl
    · intro z hz on
      have mem := listed hz on
      rw [only,List.mem_singleton] at mem
      subst z
      exact five_options (g := empty (.call "LL.验锁" (txt "6")))
        (a := .unit ⟨"任意提交",[]⟩) (b := .unit ⟨"拒绝判定",[]⟩)
        (c := .unit ⟨"六强制",[]⟩) (d := .unit ⟨"六步尾",[]⟩) verified full on.1 rfl rfl
  · let n := row "九任意" 0
    have only : rows "九任意" = [n] := rfl
    apply by_node verified full pc (decided_single only rfl)
    · intro z hz on
      have mem := listed hz on
      rw [only,List.mem_singleton] at mem
      subst z
      exact straight_usable rfl
    · intro z hz on
      have mem := listed hz on
      rw [only,List.mem_singleton] at mem
      subst z
      exact nine_options (g := Round.dayOver)
        (a := .unit ⟨"任意提交",[]⟩) (b := .unit ⟨"日末提交",[]⟩)
        (c := .unit ⟨"换日",[]⟩) verified full on.1 rfl rfl

end Rule.Progress
