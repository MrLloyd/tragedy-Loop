import Protagonist.PlotSites

/-! 从真实 powersTable 取得这一加列自己的产生条件。可复用 G12 的正式授权，
    消息、持卡人和印记的共同支持另在读点相接。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power
set_option maxRecDepth 25000
set_option maxHeartbeats 2450000

def fsKeys := ["FS.R1","FS.R2","FS.R3","FS.R4","FS.R5","FS.R6"]

def FSSelection (r : Row) := ∀ a ∈ (r.lookup "y").toList ++ Invariant.items r "x",
  ∃ name ∈ fsKeys, a = .key "规则" name

theorem in_selection {lib s env out a}
    (run : eval lib s env selected = .ok out) (mem : Has a out) :
    a ∈ (s.now.lookup "y").toList ++ Invariant.items s.now "x" := by
  rcases Agree.from_cat run mem with ⟨_,left,hit⟩|⟨_,right,hit⟩
  · have actual := Agree.one_run left hit
    rw [f,eval.eq_3,readAt] at actual
    exact List.mem_append_left _ (by rw [need_hit actual]; simp)
  · obtain ⟨_,_,_,rfl,inList⟩ := hit
    rw [f,eval.eq_3,readAt] at right
    exact List.mem_append_right _ (by rw [Invariant.items,need_hit right];exact inList)

theorem only_r6 {lib s env name out item}
    (allowed : name ∈ fsKeys) (read : eval lib s env (v "发动条文") = .ok (.key "规则" name))
    (run : eval lib s env (Round.disposable (v "发动条文")) = .ok out)
    (mem : Has item out) : name = "FS.R6" := by
  obtain ⟨_,_,_,_,sites,hit,_⟩ := flat_member run mem
  have outside : name ≠ "HSA.R9" := by
    intro eq
    subst name
    exact (by decide : "HSA.R9" ∉ fsKeys) allowed
  have others : name ∉ ["MZ.R6","LL.R7"] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl) <;> revert allowed <;> decide
  rcases or_cond sites with ⟨other,_⟩|⟨_,remaining⟩
  · have first := (checked_both other).1
    rw [E.eq,eval.eq_5,read,rule,E.key,eval.eq_1] at first
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,outside] at first
  rcases or_cond remaining with ⟨test,_⟩|⟨_,remaining⟩
  · have k := (checked_both test).2
    rw [E.has,eval.eq_5,klist,eval.eq_1,read] at k
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,
      List.contains_iff_mem] at k
    exact False.elim (others (by simpa using k))
  rcases or_cond remaining with ⟨test,_⟩|⟨_,none⟩
  · have k := (checked_both test).2
    rw [E.has,eval.eq_5,klist,eval.eq_1,read] at k
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,
      List.contains_iff_mem] at k
    rcases k with e | e | e | e
    · exact e
    all_goals subst name; revert allowed; decide
  exact False.elim (Rule.Ledger.Power.void none hit)

/-- 真实表项的三个必要见证分别来自在场人、该人的原点、同表项技能守卫。 -/
def Origin (s : Snapshot) (a z : String) :=
  ∃ env w u persons places,
    eval actLib s env live = .ok persons ∧ Has (.key "卡" a) persons ∧
    eval actLib s (("操作者",.key "卡" a)::("累计." ++ "操作者",w)::env)
      (Dusk.origins (v "操作者")) = .ok places ∧ Has (.key "区域" z) places ∧
    eval actLib s (personEnv (.key "卡" a) (.key "区域" z) u w env)
      (Round.skill (v "操作者") "主谋") = .ok (.b true)

def Issued (s : Snapshot) (z : String) : Source → Prop
  | .rumour => V.key "规则" "FS.R6" ∈ (s.now.lookup "y").toList ++ Invariant.items s.now "x"
  | .master a => Origin s a z

theorem at_five_table {s env} (phase : s.now.lookup "phase" = some (.key "文本" "5")) :
    eval actLib s env Round.five = .ok (.b true) := by
  simp [Round.five,E.eq,eval.eq_5,field_now phase,txt,E.key,eval.eq_1,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Binary.apply]

theorem offer {s env out z label stamp plus tail d}
    (scope : Rule.Ledger.Scope s.now) (fs : FSSelection s.now)
    (ok : z ∈ boardNames) (credit : Adds z plus)
    (day : s.now.lookup "day" = some (.n d))
    (phase : s.now.lookup "phase" = some (.key "文本" "5"))
    (run : eval actLib s env Round.powersTable = .ok out)
    (seen : Has (.pair label (.pair stamp (.pair plus tail))) out) :
    ∃ k, stamp = Source.stamp k d ∧ Issued s z k := by
  rw [table_parts] at run
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,h⟩
  · have guard := (clean a m).1
    rw [no,eval.eq_4,at_five_table phase] at guard
    simp [Bind.bind,Except.bind,Unary.apply] at guard
  rcases Agree.from_cat b h with ⟨_,c,m⟩|⟨_,r,h⟩
  · obtain ⟨_,x,w,_,select,present,body,m⟩ := flat_member c m
    have picked := in_selection select present
    obtain ⟨name,allowed,rfl⟩ := fs _ picked
    unfold byRule at body
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at body
    have nameEq := only_r6 allowed (by rw [v,eval.eq_2];rfl) body m
    subst name
    obtain ⟨_,_,_,_,_,_,one,found⟩ := flat_member body m
    have tag := (act_entry (Agree.one_run (clean one found).2 found)).1
    exact ⟨.rumour,print_stamp (x:="FS.R6") day phase (by rw [text,eval.eq_4,v,eval.eq_2];rfl)
      tag,picked⟩
  rcases Agree.from_cat r h with ⟨_,a,m⟩|⟨_,f,h⟩
  · obtain ⟨_,x,w,_,liv,inside,powers,mem⟩ := flat_member a m
    have link : Rule.Ledger.LiveLink actLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨card,_,rfl⟩ := scope.crew.listed _ (Rule.Ledger.in_play link scope liv inside)
    obtain ⟨_,zone,u,_,origins,site,item,h⟩ := flat_member powers mem
    rw [Death.eval_cond (at_five_table phase),if_pos rfl] at item
    obtain ⟨rfl,tag,granted⟩ := actor_site (env:=env) (u:=u) (w:=w) (a:=card) (origin:=zone)
      ok credit day phase item h
    exact ⟨.master card,tag,env,w,u,_,_,liv,inside,origins,site,granted⟩
  · exact False.elim (Rule.Ledger.Power.void f h)

end Joint.Plot
