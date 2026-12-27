import Inverse.OpeningModule
import Inverse.RecoverPlanKey
import Inverse.RecoverCover
import Inverse.RecoverPath
import Inverse.RecoverDay

/-! 在原始制作行上联合恢复规则、名单分配和日历。保留未验证的盘面反读、
    重排与编码条件，不将任意原始制作假定为已规范。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine Rule.Space.Safety RecoverPlan CastingPlan

private theorem roster_read {r} (valid : Casting.Valid r) :
    ∃ cards, r.lookup "roster" = some (.many .seq Casting.castT cards) := by
  have g : grant Casting.schema 0 .now "roster" = some (.many .seq Casting.castT) := rfl
  obtain ⟨v,read,good⟩ := legal_field valid g
  obtain ⟨xs,rfl,_⟩ := typed_many good
  exact ⟨xs,(visible_lookup g r).symm.trans read⟩

private theorem covers {r cards ns} (valid : Casting.Valid r)
    (raw : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (order : (cards.map cardName).Perm ns) : RecoverDay.CoversRoster r ns := by
  intro who mem
  have me : V.key "卡" who ∈ cards.map Invariant.key := by
    unfold Invariant.names Invariant.items at mem
    rw [raw] at mem
    exact mem
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp me
  obtain ⟨_,_,rfl,h,_⟩ := typed_pair ((legal_roster valid raw).2 c hc)
  obtain ⟨_,rfl⟩ := typed_key h
  cases eq
  exact order.mem_iff.mp (List.mem_map.mpr ⟨_,hc,rfl⟩)

/-- 联合提取同一证人的原卡序列、逐日记录、规则计划、实际开局路径。
    不要求直接构造器曾生成任何候选。 -/
theorem FirstWitness.recover {a h b w c r s t ls} (f : FirstWitness a h w c r s t ls)
    (input : board a h = .ok b) (wire : Wire.PreservesHeader a h) :
    ∃ cards xs p, r.lookup "roster" = some (.many .seq Casting.castT cards) ∧
      RecoverDay.Stored r xs ∧ FromRow r b.m p ∧ PlanCoverage.Eligible b.m p ∧
      ∃ i ∈ RecoverPath.heroes, ∃ ps : Positions,
        (ps = [] ∨ ∃ z ∈ boards, ps = [("手下",z)]) ∧
        ∃ ds, (ds = [] ∨ ∃ pair ∈ Finale.orders, ds = [RecoverPath.draw pair.1]) ∧
        ∃ d ∈ [none,some 1], pathFor i d ps ds = ls := by
  obtain ⟨cards,hc⟩ := roster_read f.valid
  obtain ⟨xs,hx⟩ := RecoverDay.stored f.valid
  obtain ⟨p,hp,ok⟩ := RecoverPlan.eligible f.valid (f.modKey input wire)
  exact ⟨cards,xs,p,hc,hx,hp,ok,RecoverPath.path_shape f.init f.run f.restored⟩

/-- F2 的逐卡槽表、局外人、复制、最终密钥与复制后覆盖一同恢复。 -/
theorem assignment {r cards ns p m} (valid : Casting.Valid r)
    (hp : FromRow r m p) (read : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (order : (cards.map cardName).Perm ns) :
    ∃ o dist, Selects ns p dist ∧ Selected r cards ns p o dist ∧
      (∀ k, o = some k → OutsideRead r cards k) := by
  have key := RecoverPlan.final_key valid hp read order
  have choices : ∃ o, OutsideChoice ns p o ∧ (∀ k, o = some k → OutsideRead r cards k) := by
    by_cases out : "局外人" ∈ ns
    · obtain ⟨k,hk,real⟩ := outside_role valid hp read order out
      exact ⟨some k,⟨by rw [if_pos out]; exact ⟨k,hk,rfl⟩,
        key _ (.inr ⟨k,rfl,real⟩)⟩,fun _ e => Option.some.inj e ▸ real⟩
    · exact ⟨none,⟨by rw [if_neg out],key _ (.inl ⟨rfl,out⟩)⟩,by simp⟩
  obtain ⟨o,ho,real⟩ := choices
  have eq : p.m = m := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hp
    rfl
  by_cases plus : p.m = "BTX+"
  · obtain ⟨dist,sel,linked⟩ := select_of_choices valid hp read order ho (RecoverPlan.cover_plus valid hp read order plus)
    exact ⟨_,dist,sel,linked,real⟩
  · obtain ⟨dist,sel,linked⟩ := select_without_cover valid hp read order ho (eq ▸ plus)
    exact ⟨_,dist,sel,linked,real⟩

/-- 选定名单、时点和领地后，与原行绑定的日历和身份见证。
    这里只陈述字段和构造等式，没有候选合法性、重放或观察判同。 -/
structure Rebuilt (b : Board) (r : Row) (cards : List V) (xs : List RecoverDay.Entry)
    (p : Plan) (ro : Roster) (l d t : Nat) (j : Json) : Prop where
  parts : ∃ ys o dist, xs.Perm ys ∧ ys.map RecoverDay.Entry.day = b.calendar ∧
    Picks ro.calendar (ys.map RecoverDay.Entry.json) ∧
    Selects (ro.places.map Prod.fst) p dist ∧
    Selected r cards (ro.places.map Prod.fst) p o dist ∧
    (∀ k, o = some k → OutsideRead r cards k) ∧
    assemble b ro (ys.map RecoverDay.Entry.json) l d t dist = some j

theorem rebuild {a h b r cards xs p ro l d t} (input : board a h = .ok b)
    (valid : Casting.Valid r) (scope : r.lookup "m" = some (.key "模组" b.m))
    (raw : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (day : RecoverDay.Stored r xs) (plan : FromRow r b.m p)
    (pick : ro ∈ rosters b) (ht : t < ro.territory)
    (names : (cards.map cardName).Perm (ro.places.map Prod.fst))
    (dates : (xs.map RecoverDay.Entry.day).Perm b.calendar) :
    ∃ j, Rebuilt b r cards xs p ro l d t j := by
  obtain ⟨ys,perm,days,cal⟩ := RecoverDay.picks valid scope day (covers valid raw names) dates
  obtain ⟨o,dist,sel,linked,real⟩ := assignment valid plan raw names
  have nd := roster_nodup input pick
  obtain ⟨i,hi,atI⟩ := (CastingPlan.get_iff nd).mpr sel
  obtain ⟨dist',eq,all⟩ := CastingPlan.get_total nd hi
  rw [atI] at eq
  cases eq
  obtain ⟨j,made⟩ := assemble_total (ys.map RecoverDay.Entry.json) l d pick all ht
  have same : ro.calendar = b.calendar.map (options b.m (ro.places.map Prod.fst)) := by
    obtain ⟨_,_,_,rfl⟩ := (rosters_iff (board_valid input)).mp pick
    rfl
  exact ⟨j,⟨ys,o,dist,perm,days,same.symm ▸ cal,sel,linked,real,made⟩⟩

theorem Rebuilt.byRules {a h b r cards xs p late student l d t j}
    (made : Rebuilt b r cards xs p (rosterFor b late student) l d t j)
    (guard : late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops)
    (eligible : PlanCoverage.Eligible b.m p)
    (hl : l < (rosterFor b late student).loops)
    (hd : d < (rosterFor b late student).days)
    (ht : t < (rosterFor b late student).territory)
    (matched : Matches a h b j.compress (familyKey r)) : ByRules a h b (familyKey r) := by
  obtain ⟨ys,_,dist,_,_,cal,sel,_,_,built⟩ := made.parts
  exact ⟨late,student,guard,p,eligible,_,cal,l,hl,d,hd,t,ht,dist,sel,j,built,matched⟩

/-- 反解候选的关键中间结论。名单及领地确定后，直接从原始行得到
    日历、身份、附参、制作计划及真实组装结果，不假定生成器反过来覆盖原行。 -/
theorem FirstWitness.build {a h b w c r s t ls cards ro l d z}
    (f : FirstWitness a h w c r s t ls) (input : board a h = .ok b)
    (wire : Wire.PreservesHeader a h)
    (raw : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (pick : ro ∈ rosters b) (hz : z < ro.territory)
    (names : (cards.map cardName).Perm (ro.places.map Prod.fst)) :
    ∃ xs p j, RecoverDay.Stored r xs ∧ FromRow r b.m p ∧ PlanCoverage.Eligible b.m p ∧
      Rebuilt b r cards xs p ro l d z j := by
  obtain ⟨xs,day⟩ := RecoverDay.stored f.valid
  obtain ⟨scope,dates⟩ := f.initial_fields input wire day
  obtain ⟨p,hp,allowed⟩ := RecoverPlan.eligible f.valid scope
  have perm : (xs.map RecoverDay.Entry.day).Perm b.calendar := by
    rw [dates]
    exact (List.mergeSort_perm _ _).symm
  obtain ⟨j,made⟩ := rebuild (l := l) (d := d) input f.valid scope raw day hp pick hz
    names perm
  exact ⟨xs,p,j,day,hp,allowed,made⟩

/-- 原定义中的任意长度量化可严格限制到首轮首次复原。
    充分性也覆盖任意未截断的长路径，必要性不要求输入两次规范化。 -/
theorem normalize_first_iff {a h b} (input : board a h = .ok b) (wire : Wire.Preserves a h) :
    NormalizeWitness a h b ↔
      ∀ w c r s t ls, FirstWitness a h w c r s t ls → ByRules a h b (familyKey r) := by
  constructor
  · intro norm w c r s t ls f
    obtain ⟨v,l,path,edge,no,ends⟩ := f.hands
    have trim : Cutoff.Trimmed a s t := by
      refine .inr ⟨v,l,path,edge,fun quiet => no ?_⟩
      intro i hi
      rw [quiet i hi]
      exact Cutoff.received_of_ends ends i hi
    exact norm w c r s t ls f.raw f.decode f.valid f.init f.run trim f.history
  · intro first w c r s t ls hw hd hv hs run _ hist
    obtain ⟨_,_,f,_⟩ := first_witness input wire hw hd hv hs (replay_reach run) hist
    exact first _ _ _ _ _ _ f

/-- 仍用同一原始证人、同一组标签。适用于组装后逐行相等（标题和限度除外）
    的情形。任意名单/日历排列或来源省写还需另证能转换到这个情形。 -/
theorem FirstWitness.by_rules_of_ordered {a h b w c r s t ls cards late student l d z}
    (f : FirstWitness a h w c r s t ls) (input : board a h = .ok b)
    (wire : Wire.PreservesHeader a h) (path : ls ∈ b.paths)
    (raw : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (guard : late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops)
    (hl : l < (rosterFor b late student).loops)
    (hd : d < (rosterFor b late student).days)
    (hz : z < (rosterFor b late student).territory)
    (names : (cards.map cardName).Perm ((rosterFor b late student).places.map Prod.fst))
    (ordered : ∀ xs p j, RecoverDay.Stored r xs → FromRow r b.m p →
      Rebuilt b r cards xs p (rosterFor b late student) l d z j →
      Casting.decode j = .ok (substitute 0 r) ∧ Wire.ReadsRow j) :
    ByRules a h b (familyKey r) := by
  have pick := (rosters_iff (board_valid input)).mpr ⟨late,student,guard,rfl⟩
  obtain ⟨xs,p,j,stored,hp,allowed,made⟩ :=
    f.build (l := l) (d := d) input wire raw pick hz names
  obtain ⟨dec,codec⟩ := ordered xs p j stored hp made
  exact made.byRules guard allowed hl hd hz (f.match_substitute path codec dec)

/-- 与公开盘面反读无关的有限标签域。商议分两类，其他动态参数都来自正式目录。
    并非所有组合都可行，仍由 replay 剔除。 -/
def launchPaths : List (List Label) :=
  RecoverPath.heroes.flatMap fun i =>
    ([] :: boards.map (fun z => [("手下",z)])).flatMap fun ps =>
      ([] :: Finale.orders.map (fun pair => [RecoverPath.draw pair.1])).flatMap fun ds =>
        [none,some 1].map fun d => pathFor i d ps ds

theorem FirstWitness.launch {a h w c r s t ls} (f : FirstWitness a h w c r s t ls) :
    ls ∈ launchPaths := by
  obtain ⟨i,hi,ps,hp,ds,hds,d,hd,eq⟩ := RecoverPath.path_shape f.init f.run f.restored
  simp only [launchPaths,List.mem_flatMap,List.mem_cons,List.mem_map]
  refine ⟨i,hi,ps,?_,ds,?_,d,by simpa using hd,eq⟩
  · rcases hp with e|⟨z,hz,e⟩
    · exact .inl e
    · exact .inr ⟨z,hz,e.symm⟩
  · rcases hds with e|⟨pair,hm,e⟩
    · exact .inl e
    · exact .inr ⟨pair,hm,e.symm⟩

theorem launch_count : launchPaths.length = 210 := by decide +kernel

/-- 无需假设代表可构造、原路径就在 b.paths 中、计划目录无重复或查询页无误。
    仍然量化原始制作文本，不把 210 当作剧本数。 -/
theorem projected_launch_iff {a h b key} (input : board a h = .ok b)
    (wire : Wire.Preserves a h) :
    OpeningProof.ProjectedSolution familyKey a h key ↔
      ∃ w, Matches a h { b with paths := launchPaths } w key := by
  constructor
  · rintro ⟨w,c,r,s,t,hw,hd,hv,hs,path,ho,rfl⟩
    obtain ⟨u,ls,f,_⟩ := first_witness input wire hw hd hv hs path ho
    exact ⟨w,c,r,s,u,ls,f.launch,hw,hd,hv,hs,f.run,f.history,rfl⟩
  · rintro ⟨w,c,r,s,t,ls,_,hw,hd,hv,hs,hr,ho,rfl⟩
    exact ⟨w,c,r,s,t,hw,hd,hv,hs,replay_reach hr,ho,rfl⟩

/-- 直接从原始制作与任意长度的成功路径到实际候选页。只给定反解的名单和
    有界坐标，规则计划、分配、日历及其页位置均由证明产生。暂不主张通过核验。 -/
theorem candidate_on_page {a h b bs ps n w c r s t cards ro l d z}
    (input : board a h = .ok b) (messages : Wire.Preserves a h)
    (header : Wire.PreservesHeader a h)
    (hw : Json.parse w = .ok c) (hd : Casting.decode c = .ok r)
    (valid : Casting.Valid r) (init : start c = .ok s) (path : Reach Round.program s t)
    (history : observeHistory a c t = .ok h)
    (raw : r.lookup "roster" = some (.many .seq Casting.castT cards))
    (pick : ro ∈ rosters b) (names : (cards.map cardName).Perm (ro.places.map Prod.fst))
    (hl : l < ro.loops) (day : d < ro.days) (hz : z < ro.territory)
    (hb : blocks b = .ok bs) (hp : plans b.m = .ok ps) (hn : 0 < n) :
    ∃ xs p j, RecoverDay.Stored r xs ∧ FromRow r b.m p ∧
      Rebuilt b r cards xs p ro l d z j ∧
      ∃ i pageOut, page b (i*n) n = .ok pageOut ∧ j.compress ∈ pageOut.texts := by
  obtain ⟨_,_,f,_⟩ := first_witness input messages hw hd valid init path history
  obtain ⟨xs,p,j,hx,src,ok,made⟩ :=
    f.build (l := l) (d := d) input header raw pick hz names
  refine ⟨xs,p,j,hx,src,made,?_⟩
  apply (pages_structural_iff hb hp hn (all_pages input hb hn)).mpr
  refine ⟨ro,pick,p,PlanCoverage.complete hp ok,j,?_,rfl⟩
  obtain ⟨ys,_,dist,_,_,cal,sel,_,_,built⟩ := made.parts
  exact (constructed_iff (roster_nodup input pick)).mpr
    ⟨_,cal,l,hl,d,day,z,hz,dist,sel,built⟩

/-- 对重排日历，保留同一日上的公开字段、真实事件、当事人，忽略秘密说明。
    逐行投影后再比较，规则副线的顺序并未放开。 -/
theorem family_permutation {r q : Row}
    (eq : RowPermutation (r.map (maskField true)) (q.map (maskField true))) :
    familyKey r = familyKey q := scriptKey_perm eq

theorem calendar_permutation {r q : Row} {xs ys : List RecoverDay.Entry}
    (order : xs.Perm ys)
    (tail : RowPermutation (r.map (maskField true)) (q.map (maskField true))) :
    RowPermutation
      ((("calendar",V.many .seq Casting.dayT (xs.map RecoverDay.Entry.value)) :: r).map (maskField true))
      ((("calendar",V.many .seq Casting.dayT
        (ys.map (fun e => ({e with secret := ""} : RecoverDay.Entry).value))) :: q).map (maskField true)) := by
  simp only [List.map_cons,maskField,List.map_map,Function.comp_def,RecoverDay.Entry.mask]
  exact .calendar (order.map (fun e => ({e with secret := ""} : RecoverDay.Entry).value)) tail

end Inverse.Opening
