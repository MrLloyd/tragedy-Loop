import Inverse.RecoverPathVote

namespace Inverse.RecoverPath
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety

private def At (s u : State) (k : String) :=
  Reach Round.program s u ∧ u.pc = pcAt k ∧ Tape Finale.launch (pcAt "首队长") u.log (pcAt k)
private def labels (s : State) := s.log.map Event.label

private theorem endpoint {arcs start log pc} (t : Tape arcs start log pc) :
    (log.getLast?.map Event.next).getD start = pc := by
  cases t with
  | nil => rfl
  | snoc => simp

section
variable {c : Lean.Json} {s : State} (init : start c = .ok s)
include init

private theorem prev {u k} (h : At s u k) (ne : k ≠ "首队长") :
    ∃ w j m l, At s w j ∧ (j,m) ∈ sources Finale.launch k ∧
      m.fits l ∧ step Round.program w l = .ok u ∧ labels u = labels w ++ [l] := by
  obtain ⟨path,pc,tape⟩ := h
  obtain ⟨xs,e,j,m,log,_,past,src,fit⟩ := Finale.previous Finale.launch_flat ne rfl tape
  cases path with
  | initial =>
    rw [Cutoff.start_empty init] at log
    simp at log
  | @extend w u l path edge =>
    obtain ⟨ms,he,_⟩ := exact_event edge
    have eq := congrArg List.dropLast (he.symm.trans log)
    simp only [List.dropLast_concat] at eq
    subst xs
    have ev := List.append_cancel_left (he.symm.trans log)
    cases ev
    exact ⟨w,j,m,l,⟨path,(endpoint (Finale.control_prefix init path)).symm.trans
      (endpoint past),past⟩,src,fit,edge,by simp [labels,he]⟩

private theorem first {u} (h : At s u "轮前") :
    ∃ i ∈ heroes, labels u = [lead i] := by
  obtain ⟨w,j,m,l,hw,src,_,edge,eq⟩ := prev init h (by decide)
  change (j,m) ∈ [("首队长",Prompt.pick)] at src
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp src)
  obtain ⟨i,hi,rfl⟩ := leader_label hw.2.1 edge
  rw [eq]
  exact ⟨i,hi,by simp [labels,(Finale.launch_previous hw.2.2).1 rfl]⟩

private theorem middle {u k} (h : At s u k) (key : k = "字母" ∨ k = "商议") :
    ∃ i ∈ heroes, ∃ ps : Opening.Positions,
      (ps = [] ∨ ∃ z ∈ Opening.boards, ps = [("手下",z)]) ∧
      ∃ ds, (ds = [] ∨ ∃ pair ∈ Finale.orders, ds = [draw pair.1]) ∧
      (k = "字母" → ds = []) ∧
      labels u = [lead i,automatic] ++ (ps.lookup "手下").toList.map area ++ ds := by
  have ne : k ≠ "首队长" := by rcases key with rfl|rfl <;> decide
  obtain ⟨w,j,m,l,hw,src,fit,edge,eq⟩ := prev init h ne
  have spec : (j,m) = ("轮前",Prompt.auto) ∨ (j,m) = ("手下初区",Prompt.pick) ∨
      ((j,m) = ("字母",Prompt.draw) ∧ k = "商议") := by
    rcases key with rfl|rfl
    · change (j,m) ∈ [("轮前",Prompt.auto),("手下初区",Prompt.pick)] at src
      rw [List.mem_cons,List.mem_singleton] at src
      exact src.imp_right Or.inl
    · change (j,m) ∈ [("轮前",Prompt.auto),("手下初区",Prompt.pick),("字母",Prompt.draw)] at src
      simpa using src
  simp only [Prod.mk.injEq] at spec
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨i,hi,he⟩ := first init hw
    exact ⟨i,hi,[],.inl rfl,[],.inl rfl,fun _ => rfl,by rw [eq,he,show l = automatic from fit]; rfl⟩
  · obtain ⟨z,hz,rfl⟩ := area_label hw.2.1 edge
    obtain ⟨p,b,mode,lb,hp,srcb,fitb,_,eb⟩ := prev init hw (by decide)
    change (b,mode) ∈ [("轮前",Prompt.auto)] at srcb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp srcb)
    obtain ⟨i,hi,he⟩ := first init hp
    exact ⟨i,hi,[("手下",z)],.inr ⟨z,hz,rfl⟩,[],.inl rfl,fun _ => rfl,
      by rw [eq,eb,he,show lb = automatic from fitb]; rfl⟩
  · obtain ⟨pair,hp,rfl⟩ := draw_label hw.2.1 edge
    obtain ⟨i,hi,ps,hps,ds,_,none,he⟩ := middle hw (.inl rfl)
    rw [none rfl,List.append_nil] at he
    exact ⟨i,hi,ps,hps,[draw pair.1],.inr ⟨pair,hp,rfl⟩,by simp,by rw [eq,he]⟩
termination_by if k = "字母" then 0 else 1
decreasing_by
  simp
  all_goals subst k; simp

/-- 初次正常复原的真实标签列。这里的 ps 只记录手下选择，d 区分手动与自动商议。 -/
theorem path_shape {u : State} {ls : List Label}
    (run : replay Round.program s ls = .ok u) (cut : Cutoff.FirstRestore u) :
    ∃ i ∈ heroes, ∃ ps : Opening.Positions,
      (ps = [] ∨ ∃ z ∈ Opening.boards, ps = [("手下",z)]) ∧
      ∃ ds, (ds = [] ∨ ∃ pair ∈ Finale.orders, ds = [draw pair.1]) ∧
      ∃ d ∈ [none,some 1], Opening.pathFor i d ps ds = ls := by
  have p := replay_reach run
  have initial : At s u "轮初强制" := ⟨p,cut.1,Cutoff.first_launch init p cut⟩
  obtain ⟨w,j,m,l,hw,src,fit,_,eu⟩ := prev init initial (by decide)
  change (j,m) ∈ [("复原",Prompt.auto)] at src
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp src)
  obtain ⟨v,k,mode,a,hv,key,_,edge,ew⟩ := prev init hw (by decide)
  change (k,mode) ∈ [("商议",Prompt.pick),("商议",Prompt.auto)] at key
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
  have hkey : k = "商议" := key.elim And.left And.left
  subst k
  obtain ⟨i,hi,ps,hps,ds,hds,_,he⟩ := middle init hv (.inr rfl)
  refine ⟨i,hi,ps,hps,ds,hds,?_⟩
  have eq : labels u = ls := by
    rw [labels,Cutoff.replay_log run,Cutoff.start_empty init,List.map_nil,List.nil_append]
  rw [← eq,eu,ew,he,show l = automatic from fit,List.append_assoc _ [a] [automatic]]
  rcases vote_label hv.2.1 edge hw.2.1 with rfl|rfl
  · exact ⟨some 1,by simp,rfl⟩
  · exact ⟨none,by simp,rfl⟩

end

/-- 识别出路径以后，连接观察时只需核对首队长、手下位置、商议开关和同一抽取。
    其他角色的位置不参与路径筛选，自动商议时 d = none 与 d = some 0 等价。 -/
theorem path_member {a : Audience} {m leader i : String} {d mode : Option Nat}
    {places ps : Opening.Positions} {msgs : List (List Observation.Message)}
    {ds ls : List Label}
    (shape : Opening.pathFor i mode ps ds = ls)
    (captain : leader = i) (henchman : places.lookup "手下" = ps.lookup "手下")
    (switch : d = some 1 ↔ mode = some 1)
    (letters : (m ≠ "LL" ∧ ds = []) ∨
      (m = "LL" ∧ ∃ pair ∈ Finale.orders, ds = [draw pair.1] ∧
        ∀ p ∈ a.seats.zip msgs, ∃ x, (heroes.zip pair.2).lookup p.1 = some x ∧
          ("字母",[x]) ∈ p.2)) :
    ls ∈ Opening.openingPaths a m leader d places msgs := by
  have same : Opening.pathFor leader d places ds = ls := by
    rw [← shape]
    simp only [Opening.pathFor,captain,henchman,beq_iff_eq,switch]
  apply Opening.openingPaths_iff.mpr
  rcases letters with ⟨hm,rfl⟩|⟨hm,pair,hp,rfl,ok⟩
  · exact .inl ⟨hm,same⟩
  · exact .inr ⟨hm,pair,hp,ok,same⟩

end Inverse.RecoverPath
