import Inverse.OpeningCoverage
import Inverse.HistoryWire
import Inverse.HandSource
import Inverse.RecoverPlan
import Inverse.RetuneRestore

/-! 对原始证人消去静默尾段、发牌来源、规则计划存在性。
    见 docs/inverse/shared-checks.md。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine OpeningProof

/-- 不预设输入顺序或规范代表。保留原制作、一次共用的选择路径和首次复原。 -/
structure FirstWitness (a : Audience) (h w : String) (c : Json) (r : Row)
    (s t : State) (ls : List Label) : Prop where
  raw : Json.parse w = .ok c
  decode : Casting.decode c = .ok r
  valid : Casting.Valid r
  init : start c = .ok s
  run : replay Round.program s ls = .ok t
  restored : Cutoff.FirstRestore t
  hands : Cutoff.FirstHands a s t
  history : observeHistory a c t = .ok h

theorem FirstWitness.length {a h w c r s t ls} (f : FirstWitness a h w c r s t ls) :
    4 ≤ ls.length ∧ ls.length ≤ 6 ∧ ls.getLast? = some Rule.Space.Cost.automatic := by
  have eq := Cutoff.replay_log f.run
  rw [Cutoff.start_empty f.init,List.map_nil,List.nil_append] at eq
  rw [← eq,List.length_map,List.getLast?_map]
  exact Cutoff.restore_length f.init (replay_reach f.run) f.restored

/-- 从任意成功原路径中直接提取同一制作的首盘证人。 -/
theorem first_witness {a h b w c r s t} (input : board a h = .ok b)
    (wire : Wire.Preserves a h) (hw : Json.parse w = .ok c)
    (hd : Casting.decode c = .ok r) (hv : Casting.Valid r) (hs : start c = .ok s)
    (path : Reach Round.program s t) (ho : observeHistory a c t = .ok h) :
    ∃ u ls, FirstWitness a h w c r s u ls ∧ Reach Round.program u t ∧ Cutoff.Silent a u t := by
  obtain ⟨ls,u,run,_,_,_,restored,hands,tail,silent,history⟩ :=
    Hand.cut_restore hs path ho (Wire.ends input wire ho)
  exact ⟨u,ls,⟨hw,hd,hv,hs,run,restored,hands,history⟩,tail,silent⟩

/-- 等价式覆盖任意制作投影。前向同时得到来自同一原始制作行的规则计划。 -/
theorem projected_first_iff {P a h b key} (input : board a h = .ok b)
    (wire : Wire.Preserves a h) :
    ProjectedSolution P a h key ↔
      ∃ w c r s t ls m p, FirstWitness a h w c r s t ls ∧
        r.lookup "m" = some (.key "模组" m) ∧ RecoverPlan.FromRow r m p ∧
        PlanCoverage.Eligible m p ∧ P r = key := by
  constructor
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,path,ho,rfl⟩
    obtain ⟨u,ls,f,_⟩ := first_witness input wire hw hd hv hs path ho
    obtain ⟨m,hm,p,fromRow,elig⟩ := RecoverPlan.recover hv
    exact ⟨w,c,r,s,u,ls,m,p,f,hm,fromRow,elig,rfl⟩
  · rintro ⟨w,c,r,s,t,ls,_,_,f,_,_,_,rfl⟩
    exact ⟨w,c,r,s,t,f.raw,f.decode,f.valid,f.init,replay_reach f.run,f.history,rfl⟩

/-- 必要条件。联合历史是数组，制作必须是对象，两种压缩文本必可区分。
    这里不假设任何 JSON 往返定理。 -/
theorem normalize_separates {h b key} (input : board .team h = .ok b)
    (normalize : NormalizeWitness .team h b)
    (sol : ProjectedSolution familyKey .team h key) : ∃ j : Json, j.compress ≠ h := by
  obtain ⟨w,c,r,s,t,ls,hw,hd,hv,hs,run,cut,ho,rfl⟩ := Cutoff.projected_trim_iff.mp sol
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,_,hit⟩ := normalize w c r s t ls hw hd hv hs run cut ho
  obtain ⟨d,_,_,_,_,_,parsed,decoded,_⟩ := hit
  refine ⟨j,fun eq => ?_⟩
  obtain ⟨x,_,_,hx,views,_⟩ := Wire.read_shape input
  rw [eq,hx] at parsed
  cases parsed
  cases d <;> first | contradiction | cases views | cases decoded

/-- 标题置空，仙人限度代入任意自然数；保持原始日历与名单的排列。 -/
def substitute (y : Nat) (r : Row) : Row := HermitCasting.blankTitle (HermitCasting.retune y r)

theorem substitute_key (y : Nat) (r : Row) : familyKey (substitute y r) = familyKey r := by
  rw [← HermitCasting.retune_key y r]
  unfold substitute familyKey
  congr 1
  rw [HermitCasting.blankTitle,List.map_map,List.map_inj_left]
  rintro ⟨k,v⟩ _
  simp only [Function.comp_apply]
  by_cases h : k = "title"
  · subst k; rfl
  · rw [if_neg h]

theorem substitute_valid (y : Nat) (r : Row) :
    Casting.Valid (substitute y r) ↔ Casting.Valid r := by
  rw [substitute,HermitCasting.blank_valid_iff,HermitCasting.retune_valid_iff]

theorem substitute_replay {a h w c r s t ls} (f : FirstWitness a h w c r s t ls)
    {d y} (hd : Casting.decode d = .ok (substitute y r)) :
    ∃ u v, start d = .ok u ∧ replay Round.program u ls = .ok v ∧ Cutoff.FirstRestore v ∧
      (∀ i, observeHistory i c t = observeHistory i d v) ∧ observeHistory a d v = .ok h := by
  have parsed := (Casting.legal_iff _ _).mpr ⟨f.decode,f.valid⟩
  have parsed' := (Casting.legal_iff _ _).mpr ⟨hd,(substitute_valid y r).mpr f.valid⟩
  have same : Retune.RowEq r (substitute y r) := by
    intro k hk ht
    rw [substitute,HermitCasting.blank_other _ k ht,HermitCasting.retune_other y r k hk]
  obtain ⟨u,v,init,run,cut,all⟩ :=
    Retune.opening_restore parsed parsed' same f.init f.run f.restored
  exact ⟨u,v,init,run,cut,all,(all a).symm.trans f.history⟩

/-- 配置文本只需恢复同一制作行。允许对象内的键顺序及树形变化。 -/
def Wire.ReadsRow (j : Json) : Prop :=
  ∀ row, Casting.decode j = .ok row →
    ∃ d, Json.parse j.compress = .ok d ∧ Casting.decode d = .ok row

theorem FirstWitness.match_substitute {a h w c r s t ls} (f : FirstWitness a h w c r s t ls)
    {b : Board} {j y} (path : ls ∈ b.paths) (wire : Wire.ReadsRow j)
    (hd : Casting.decode j = .ok (substitute y r)) : Matches a h b j.compress (familyKey r) := by
  obtain ⟨d,read,dec⟩ := wire _ hd
  obtain ⟨u,v,init,run,_,_,hist⟩ := substitute_replay f dec
  exact ⟨d,_,u,v,ls,path,read,dec,(substitute_valid y r).mpr f.valid,init,run,hist,
    substitute_key y r⟩

end Inverse.Opening
