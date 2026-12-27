import Rules.PowerRequestsPerson

/-! 任意能力的表查找保留加扣关系，涵盖第九阶段的丧尸虚位移动。 -/
namespace Rule.Ledger.Power
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem lookup_safe {lib s env u src key needle fallback}
    (P : V → Prop)
    (src_ok : ∀ rows, eval lib s env src = .ok rows → ∀ k d, Has (.pair k d) rows → P d)
    (empty_ok : ∀ initial, eval lib s env fallback = .ok initial → P initial)
    (diff : ("命中." ++ key == key) = false)
    (run : eval lib s env (Deal.lookup key src needle fallback) = .ok u) : P u := by
  rw [Deal.lookup,eval.eq_8] at run
  obtain ⟨_,rows,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,ini,rest⟩ := ok_bind rest
  refine Agree.accumulates P (empty_ok _ ini) rest ?_
  intro a x b hx ha e
  rw [eval.eq_6] at e
  obtain ⟨_,_,k⟩ := ok_bind e
  split at k <;> try contradiction
  split at k
  · rw [E.second,eval.eq_4] at k
    obtain ⟨_,hit,snd⟩ := ok_bind k
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at hit
    cases hit
    cases x <;> try contradiction
    cases snd
    exact src_ok _ rows _ _ ⟨_,_,_,rfl,hx⟩
  · simp only [v,eval.eq_2,List.lookup_cons,diff,beq_self_eq_true,need,Except.ok.injEq] at k
    cases k
    exact ha

theorem switch_ok {lib s env xs z u}
    (known : ∃ a ∈ boardNames, eval lib s env z = .ok (.key "区域" a))
    (valid : ∀ p ∈ boardNames.zip xs, p.2 ∈ boardNames)
    (run : eval lib s env (switchAreas xs z) = .ok u) :
    u ∈ boardNames.map (V.key "区域") := by
  refine lookup_safe (fun b => b ∈ boardNames.map (V.key "区域")) ?_ ?_ (by decide) run
  · intro rows e k d h
    rw [eval.eq_1] at e
    cases e
    obtain ⟨_,_,_,eq,m⟩ := h
    cases eq
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp m
    cases eq
    exact List.mem_map_of_mem (valid p hp)
  · intro initial e
    obtain ⟨a,ha,read⟩ := known
    rw [read] at e
    cases e
    exact List.mem_map_of_mem ha

theorem adjacent_board {lib s env z rows u}
    (run : eval lib s env (adjacent z) = .ok rows) (m : Has u rows) :
    u ∈ boardNames.map (V.key "区域") := by
  rcases or_cond run with ⟨test,yes⟩|⟨_,no⟩
  · have known := on_board test
    rcases Agree.from_cat yes m with ⟨_,e,h⟩|⟨_,e,h⟩
    · exact switch_ok known (by decide) (Agree.one_run e h)
    · exact switch_ok known (by decide) (Agree.one_run e h)
  · exact False.elim (void no m)

theorem plot_credit {lib s env z u a}
    (ok : a ∈ boardNames) (free : independent "区注入" z)
    (read : eval lib s env z = .ok (.key "区域" a))
    (run : eval lib s env (Stock.value (fromArea z) (token "密") (.n 1)) = .ok u) :
    Certified s.now u := by
  exact single_line (.inr (List.mem_map_of_mem ok)) (k:=.key "种类" "密") (by decide)
    (area_value free read ok) (by rw [token,E.key,eval.eq_1];rfl) run

theorem zombie {lib s env out old} (run : eval lib s env zombiePowers = .ok out) :
    Entries s.now old out := by
  intro x mem
  obtain ⟨_,_,_,_,_,_,body,h⟩ := flat_member (clean run mem).2 mem
  rcases Agree.from_cat body h with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member e m
    obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member (clean e m).2 m
    exact blank (Agree.one_run e m)
  · obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member (clean e m).2 m
    obtain ⟨_,_,_,_,src,hit,one,seen⟩ := flat_member e m
    obtain ⟨a,ok,rfl⟩ := List.mem_map.mp (adjacent_board src hit)
    apply plain_item (Agree.one_run one seen)
    exact fun _ posted => plot_credit (z:=v "尸邻") ok (by decide)
      (by rw [v,eval.eq_2];rfl) posted

theorem table {lib s env out old} (link : LiveLink lib) (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old))
    (run : eval lib s env powersTable = .ok out) : Entries s.now old out := by
  simp only [powersTable,together,List.foldr_cons,List.foldr_nil] at run
  intro x mem
  rcases Agree.from_cat run mem with ⟨_,e,m⟩|⟨_,e,m⟩
  · exact zombie (clean e m).2 x m
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,body,h⟩ := flat_member e m
    rcases or_cond body with ⟨_,e⟩|⟨_,e⟩
    · obtain ⟨_,_,_,_,_,_,one,seen⟩ := flat_member e h
      obtain ⟨guard,issued⟩ := clean one seen
      obtain ⟨a,ok,read⟩ := on_board guard
      apply plain_item (Agree.one_run issued seen)
      exact fun _ posted => plot_credit ok (by decide) read posted
    · exact blank (Agree.one_run (clean e h).2 h)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,a,w,_,src,hit,body,h⟩ := flat_member e m
    obtain ⟨_,z,u,_,_,_,body,h⟩ := flat_member body h
    rcases or_cond body with ⟨_,e⟩|⟨_,e⟩
    · exact fifth (env:=env) (z:=z) (u:=u) (w:=w) link ready look (in_play link ready src hit) e x h
    · exact ninth link ready e x h
  · exact False.elim (void e m)

def Declared (r : Row) (old : List Count) (result : V) :=
  ∀ stamp data, result = .pair stamp data → Payload r old data

theorem declared {s env out old} (ready : Scope s.now)
    (look : s.now.lookup "tokens" = some (cells old))
    (run : eval program.library s env (.call "G12.声明" Flow.x) = .ok out) :
    Declared s.now old out := by
  have pos : locate "G12.声明" program.library = some
      (⟨"G12.声明","输入",optionT,.pair stampT payloadT,actTaken⟩,program.library.drop 2) := by rfl
  rw [eval.eq_9,pos] at run
  obtain ⟨input,_,decl⟩ := ok_bind run
  change eval (program.library.drop 2) s [("输入",input)] actTaken = .ok out at decl
  unfold actTaken at decl
  refine lookup_safe (Declared s.now old) ?_ ?_ (by decide) decl
  · intro rows e k d hit
    have pos2 : locate "G12.J任意" (program.library.drop 2) =
        some (pureDef "G12.J任意" (seqT powerT) powersTable,program.library.drop 3) := by rfl
    rw [actTable,expr,eval.eq_9,pos2] at e
    obtain ⟨a,_,e⟩ := ok_bind e
    have link : LiveLink (program.library.drop 3) := ⟨_,_,rfl,rfl,rfl⟩
    have good := table (env:=[("_单位",a)]) link ready look e _ hit
    intro stamp data eq
    exact good k stamp data (congrArg (V.pair k) eq)
  · intro initial e stamp data eq
    obtain ⟨_,_,_,body,rfl⟩ := Agree.pair_run e
    cases eq
    apply charges body
    intro p _ add _
    rw [Stock.noCounts,E.empty,eval.eq_1] at add
    cases add
    exact .inl empty_lines

end Rule.Ledger.Power
