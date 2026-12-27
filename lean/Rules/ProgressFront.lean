import Rules.ProgressAnchor

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def outside := ["九任意","五任意","六友好","分流"]
def fronts (k : String) : List String :=
  if stops.contains k then [k] else
  if ["首队长","轮前","手下初区","字母","商议"].contains k then ["答题","轮初任意"] else
  if ["复原","轮初强制","轮初提交","轮初尾","轮初步尾","轮初附身提交","轮初附身尾","轮初附身完成"].contains k then ["轮初任意"] else
  if ["决战准备","判定","整组推理"].contains k then ["答题"] else
  if ["登场","日初","感应提交","感应尾","开始放置","后手放置","放置0","放置1","放置2","翻开","方向","方向提交","方向尾","邪教","增加","增加提交","增加尾","减少","减少提交","减少尾","回收","五强制","五提交","五尾","五步尾"].contains k then ["五任意","分流"] else
  if ["六强制","六提交","六尾","六步尾"].contains k then ["六友好","分流"] else
  if ["七步尾","事件步尾","九步尾","事件尾","事件尾提交","事件尾完成","进入交替","交替","九强制","九日槽","九日槽尾","九附身提交","九附身死时","九附身死时提交","九附身死时尾","九附身死时再","九附身尾","九附身续","九取下","九前步尾","九参数","九强制提交","九强制死时","九强制死时提交","九强制死时尾","九强制死时再","九强制完成","九完成后","七完成后","七愚者","七愚者尾","七现象"].contains k then ["九任意","分流"] else
  if ["日末步尾","日末提交","日末完成","日末完成后"].contains k then ["分流","换日"] else
  if ["轮末","奖励","快照"].contains k then ["分流"] else
  outside
def openRoom (k : String) := fronts k == outside
def related (x y : String) := stops.contains x || (fronts y).all (fronts x).contains

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4500000 in
theorem fronts_graph : Finale.roundGraph.all (fun a => match a.dest with
    | .jump k => related a.source k
    | _ => true) = true := by decide +kernel

theorem one_link {c first s t l x y} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt x)
    (edge : step Round.program s l = .ok t) (arr : t.pc = pcAt y) :
    related x y = true := by
  obtain ⟨_,_,_,_,e⟩ := transit verified init reach edge
  have rule := List.all_eq_true.mp fronts_graph _ e.arc
  simpa only [e.jump arr,same_pc (e.pc.symm.trans pc)] using rule

theorem Leg.live {c first s t k}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (path : Leg s t) (dest : t.pc = pcAt k) :
    ∃ j, s.pc = pcAt j := by
  rcases (Finale.round_prefix init reach).2 with ⟨_,h⟩|⟨_,_,done⟩
  · exact ⟨_,h⟩
  · cases path with
    | halt => rw [done] at dest; contradiction
    | step _ after _ =>
      obtain ⟨_,norm,_⟩ := edge_iff.mp (reviewStep_iff.mp after).1
      simp [normalize,done] at norm

theorem path_front {c first s t x k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (path : Leg s t)
    (pc : s.pc = pcAt x) (dest : t.pc = pcAt k) (terminal : k ∈ stops) :
    k ∈ fronts x := by
  induction path generalizing x with
  | halt =>
    rw [same_pc (pc.symm.trans dest),fronts,if_pos (List.contains_iff_mem.mpr terminal)]
    exact List.mem_singleton_self _
  | step off edge next ih =>
    have move := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach move
    obtain ⟨j,here⟩ := next.live init later dest
    have target := ih later here dest
    have arrow := one_link verified init reach pc move here
    rcases Bool.or_eq_true_iff.mp arrow with bad|all
    · exact False.elim (off x (List.contains_iff_mem.mp bad) pc)
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp all k target)

end Rule.Progress
