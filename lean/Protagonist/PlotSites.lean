import Protagonist.PlotCharged

/-! 版图与卡注入不相交。拆开真实 G12 表项的同一印记、同一加列和原点，
    不能从其他表项借用技能、区域、行动者或日号。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

def Adds (z : String) (plus : V) :=
  ∃ n, Has (.pair (.pair (.key "位置" z) (.key "种类" "密")) (.n n)) plus

theorem not_card {lib s env z e} (ok : z ∈ boardNames) :
    eval lib s env (fromCard e) ≠ .ok (.key "位置" z) := by
  intro hit
  refine lookup_safe (fun u => u ≠ V.key "位置" z) ?_ ?_ (by decide) hit rfl
  · intro rows input k d m eq
    rw [embedding,eval.eq_1] at input
    cases input
    obtain ⟨_,_,_,same,inside⟩ := m
    cases same
    subst d
    obtain ⟨a,listed,row⟩ := List.mem_map.mp inside
    cases row
    have apart : characterNames.all (fun a => !boardNames.contains a) = true := by decide
    have conflict := List.all_eq_true.mp apart _ listed
    rw [List.contains_iff_mem.mpr ok] at conflict
    cases conflict
  · intro u run eq
    rw [pos,E.key,eval.eq_1] at run
    cases run
    have ne : z ≠ "无位置" := by intro h; subst z; exact (by decide : "无位置" ∉ boardNames) ok
    exact ne (V.key.inj eq).2.symm

theorem adds_at {lib s env z e kind n plus} (credit : Adds z plus)
    (run : eval lib s env (Stock.value e kind n) = .ok plus) :
    eval lib s env e = .ok (.key "位置" z) := by
  obtain ⟨_,mem⟩ := credit
  obtain ⟨_,_,pair,_,eq⟩ := Agree.pair_run (Agree.one_run run mem)
  cases eq
  obtain ⟨_,_,place,_,eq⟩ := Agree.pair_run pair
  cases eq
  exact place

theorem act_entry {lib s env hd tag plus rest label stamp amount tail}
    (run : eval lib s env (E.pair hd (.pair tag (.pair plus rest))) =
      .ok (.pair label (.pair stamp (.pair amount tail)))) :
    eval lib s env tag = .ok stamp ∧ eval lib s env plus = .ok amount := by
  obtain ⟨_,_,_,a,eq⟩ := Agree.pair_run run
  cases eq
  obtain ⟨_,_,t,b,eq⟩ := Agree.pair_run a
  cases eq
  obtain ⟨_,_,m,_,eq⟩ := Agree.pair_run b
  cases eq
  exact ⟨t,m⟩

theorem card_only {lib s env hd tag e kind n rest label stamp plus tail z}
    (ok : z ∈ boardNames) (credit : Adds z plus)
    (run : eval lib s env (E.pair hd (.pair tag
      (.pair (Stock.value (fromCard e) kind n) rest))) =
       .ok (.pair label (.pair stamp (.pair plus tail)))) : False :=
  not_card ok (adds_at credit (act_entry run).2)

theorem no_credit {lib s env hd tag rest label stamp plus tail z}
    (credit : Adds z plus)
    (run : eval lib s env (E.pair hd (.pair tag (.pair Stock.noCounts rest))) =
       .ok (.pair label (.pair stamp (.pair plus tail)))) : False :=
  Rule.Ledger.Power.void (act_entry run).2 credit.choose_spec

theorem cards_miss {lib s env z people}
    (ok : z ∈ boardNames) {u}
    (run : eval lib s env (collect "同区卡" people placeT (fromCard (v "同区卡"))) = .ok u)
    (mem : Has (.key "位置" z) u) : False := by
  obtain ⟨_,_,_,_,_,_,one,hit⟩ := flat_member run mem
  exact not_card ok (Agree.one_run one hit)

theorem menu_site {lib s env z x origin out}
    (ok : z ∈ boardNames) (free : Rule.Ledger.independent "区注入" origin)
    (run : eval lib s env (plotMenu x origin) = .ok out)
    (mem : Has (.key "位置" z) out) :
    eval lib s env origin = .ok (.key "区域" z) := by
  rcases or_cond run with ⟨test,yes⟩|⟨_,no⟩
  · rcases Agree.from_cat yes mem with ⟨_,cards,h⟩|⟨_,board,h⟩
    · exact False.elim (cards_miss ok cards h)
    · obtain ⟨_,listed,read⟩ := on_board test
      have found := Agree.one_run board h
      rw [Rule.Ledger.area_value free read listed] at found
      cases found
      exact read
  · exact False.elim (cards_miss ok no mem)

theorem print_stamp {lib s env a x d stamp}
    (day : s.now.lookup "day" = some (.n d))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (actor : eval lib s env a = .ok (.key "文本" x))
    (run : eval lib s env (Round.stamp a (txt "密")) = .ok stamp) :
    stamp = receipt (.n d) (.key "文本" "5") (.key "文本" x) "密" := by
  rw [Round.stamp,E.pair,eval.eq_5,field_now day,E.pair,eval.eq_5,field_now phase,
    E.pair,eval.eq_5,actor,txt,E.key,eval.eq_1] at run
  cases run
  rfl

/-- 每个角色表只允许主谋行把密放入发动区。 -/
theorem actor_site {lib s env a u w z origin out label stamp plus tail d}
    (ok : z ∈ boardNames) (credit : Adds z plus)
    (day : s.now.lookup "day" = some (.n d))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (run : eval lib s (personEnv (.key "卡" a) origin u w env)
      (Round.everyTarget (v "操作者") (v "发动区")) = .ok out)
    (mem : Has (.pair label (.pair stamp (.pair plus tail))) out) :
    origin = .key "区域" z ∧ stamp = (Source.master a).stamp d ∧
      eval lib s (personEnv (.key "卡" a) origin u w env) (Round.skill (v "操作者") "主谋") =
        .ok (.b true) := by
  simp only [Round.everyTarget,Round.together,List.foldr_cons,List.foldr_nil] at run
  rcases Agree.from_cat run mem with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨guard,chosen⟩ := clean e m
    obtain ⟨_,q,_,_,menu,h,one,found⟩ := flat_member chosen m
    obtain ⟨tag,amount⟩ := act_entry (Agree.one_run one found)
    have place := adds_at credit amount
    rw [v,eval.eq_2] at place
    have eq : q = .key "位置" z := Except.ok.inj place
    subst q
    have zone := menu_site (origin:=v "发动区") ok (by decide) menu h
    rw [v,eval.eq_2] at zone
    exact ⟨Except.ok.inj zone,print_stamp (x:=a) day phase (by rw [text,eval.eq_4,v,eval.eq_2];rfl)
      tag,(checked_both guard).1⟩
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
    exact False.elim (card_only ok credit (Agree.one_run one found))
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,body,h⟩ := flat_member e m
    rcases Agree.from_cat body h with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact False.elim (card_only ok credit (Agree.one_run (clean e m).2 m))
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · exact False.elim (card_only ok credit (Agree.one_run (clean e m).2 m))
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
      exact False.elim (no_credit credit (Agree.one_run one found))
    rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
    · obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member (clean e m).2 m
      exact False.elim (card_only ok credit (Agree.one_run one found))
    · exact False.elim (Rule.Ledger.Power.void e m)
  rcases Agree.from_cat e m with ⟨_,e,m⟩|⟨_,e,m⟩
  · obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member (clean e m).2 m
    obtain ⟨_,_,_,_,_,_,e,m⟩ := flat_member e m
    obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member e m
    exact False.elim (card_only ok credit (Agree.one_run one found))
  · exact False.elim (Rule.Ledger.Power.void e m)

end Joint.Plot
