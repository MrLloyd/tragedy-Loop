import Protagonist.ModuleRoundHolder

/-! 14 号选择中的每个版图区，均有来自同一制作行且满足相应规则的持有者。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}

variable {aKey zone person : String} {tableRow actor : V}


def Stamp (c : Context) (p : Scope) (e : Section) (key area : String) : Prop :=
  area ∈ Make.boards ∧
   ((key = "HSA.R3" ∧ (p.plan.y == "HSA.R3") = true ∧ hasHost c p e.start.post.cycle area "鬼魂") ∨
    (key = "HSA.R12" ∧ p.plan.x.contains "HSA.R12" = true ∧ hasHost c p e.start.post.cycle area "魔女"))

variable {c : Context} {p : Scope}
theorem Stamp.selected (h : Stamp c p e k zone) {name : String}
    (ok : (k = "HSA.R3" → name ≠ "魔女") ∧ (k = "HSA.R12" → name ≠ "鬼魂")) :
    Origins.Selected (Origins.host c p e zone name) := by
  rcases h.2 with ⟨eq,yes,a,mem,area,base,read,front,back⟩|⟨eq,yes,a,mem,area,base,read,front,back⟩
  · refine ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,area⟩),?_⟩
    simp [Scope.slot,read,front,back,yes,ok.1 eq]
  · refine ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,area⟩),?_⟩
    simp [Scope.slot,read,front,back,List.contains_iff_mem.mp yes,ok.2 eq]

def hostVal (key area : String) := V.pair (.key "文本" key) (.many .seq Casting.textT [.key "文本" area])

theorem stage_selected (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (ctx : Row) :
    eval program.library (stageView s) ctx Casting.selected = .ok (.many .seq ruleT (mainSides g)) := by
  have main : (stageView s).now.lookup "y" = some (.key "规则" g.p.y) :=
    (visible_lookup (by rfl) _).trans ((configured dec init prev (k:="y") (by decide)).trans rfl)
  have extra : (stageView s).now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))) :=
    (visible_lookup (by rfl) _).trans ((configured dec init prev (k:="x") (by decide)).trans rfl)
  rw [Casting.selected,E.cat,E.one,eval.eq_5,eval.eq_4,field_now main,field_now extra]
  rfl

theorem option_stamp {face : String} {value out : V}
    (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (whereAt : s.pc = pcAt "轮初任意") (seat : v.seat ∈ who)
    (rest : Reach program s t) (other : q.header.m ≠ "FS") (cycle : e.start.post.cycle = loopN s)
    (which : k = "HSA.R3" ∧ face = "鬼魂" ∨ k = "HSA.R12" ∧ face = "魔女")
    (run : eval program.library (stageView s) env (hostOptions k face) = .ok out)
    (has : Has value out) :
    ∃ area, value = hostVal k area ∧ Stamp (observed t q v) (exactScope z g d) e k area := by
  rcases or_cond run with ⟨allow,choices⟩|⟨_,none⟩
  · have enabled := (checked_both allow).1
    rw [Letters.picked_rule (stage_selected dec init prev env)] at enabled
    obtain ⟨_,_,_,source,rfl,each⟩ := Event.Routes.each_collected choices
    obtain ⟨_,_,_,eq,m⟩ := has
    cases eq
    obtain ⟨cell,valid,_,made⟩ := each value m
    obtain ⟨_,_,boards,mem,holds⟩ := Agree.kept (x:=cell) source ⟨_,_,_,rfl,valid⟩
    rw [Deal.boards,eval.eq_1] at boards
    cases boards
    obtain ⟨_,_,_,eq,m⟩ := mem
    change V.many .seq areaT (boardNames.map (V.key "区域")) = _ at eq
    cases eq
    obtain ⟨area,yes,rfl⟩ := List.mem_map.mp m
    have holder := original_holder dec init prev whereAt seat rest other holds
    rw [← cycle] at holder
    refine ⟨area,?_,yes,?_⟩
    · simp only [Round.act,fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,txt,E.key,E.pair,
        Deal.text,Casting.v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1] at made
      cases made;rfl
    · have sides := sides_actual dec init
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [sides.main_eval (by decide +kernel)] at enabled
        exact .inl ⟨rfl,V.b.inj (Except.ok.inj enabled),holder⟩
      · rw [sides.side_eval (by decide +kernel)] at enabled
        exact .inr ⟨rfl,V.b.inj (Except.ok.inj enabled),holder⟩
  · rw [E.empty,eval.eq_1] at none
    cases none
    obtain ⟨_,_,_,eq,m⟩ := has
    cases eq; contradiction



theorem menu_stamp {value out : V}
    (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (whereAt : s.pc = pcAt "轮初任意") (seat : v.seat ∈ who)
    (rest : Reach program s t) (other : q.header.m ≠ "FS") (cycle : e.start.post.cycle = loopN s)
    (run : eval program.library (stageView s) env hostMenu = .ok out)
    (has : Has value out) :
    Labelled "结束" value ∨ ∃ k area, value = hostVal k area ∧
      Stamp (observed t q v) (exactScope z g d) e k area := by
  rcases Agree.from_cat run has with ⟨_,stop,m⟩|⟨_,menu,m⟩
  · exact .inl (end_label stop m)
  right
  rcases Agree.from_cat menu m with ⟨_,run,mem⟩|⟨_,run,mem⟩
  · exact ⟨_,option_stamp dec init prev whereAt seat rest other cycle (.inl ⟨rfl,rfl⟩) run mem⟩
  · exact ⟨_,option_stamp dec init prev whereAt seat rest other cycle (.inr ⟨rfl,rfl⟩) run mem⟩

theorem menu_area (valid : zone ∈ Make.boards) :
    eval lib snap (("输入",hostVal k zone)::env) fromMenu =
      .ok (placesOf [.key "位置" zone]) := by
  have one := InitialZone.unique_row (as:=boardNames) (by decide) (a:=zone) valid
  unfold fromMenu
  have h := @keep_eval String lib snap (("输入",hostVal k zone)::env) "初附着" placeT
    allBoards (Flow.x.second.has (Deal.text (Casting.v "初附着"))) boardNames (V.key "位置")
    (fun a => a == zone) (by decide) (by rw [allBoards,klist,eval.eq_1];rfl)
  rw [one] at h
  apply h _ (by intros;rfl)
  intro a _ vs
  simp [iter,Flow.x,E.has,E.second,Deal.text,Casting.v,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,
    hostVal,need,Unary.apply,Binary.apply,Bind.bind,Except.bind]

  exact Bool.eq_iff_iff.mpr (by simp)

theorem advance_host (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (start : Passed root s u "轮初任意") (seat : v.seat ∈ who) (rest : Reach program s t)
    (other : q.header.m ≠ "FS") (cycle : e.start.post.cycle = loopN s)
    (dest : u.pc = pcAt "轮初附身提交") :
    ∃ k area, Stamp (observed t q v) (exactScope z g d) e k area ∧
      V.key "文本" k ∉ Invariant.items s.now "openDone" ∧
      u.now.lookup "openingKey" = some (.key "文本" k) ∧
      u.now.lookup "attachment" = some (placesOf [.key "位置" area]) := by
  obtain ⟨prev,n,_,_,act,key⟩ := start
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
  have rows : n.node ∈ Rule.Progress.rows "轮初任意" := List.mem_filter.mpr ⟨leg.mem,beq_iff_eq.mpr key⟩
  rw [host_checks.1] at rows
  have row := List.mem_singleton.mp rows
  have pc := leg.pc
  rw [key] at pc
  obtain ⟨tag,valid,fresh,read,_⟩ := host_pick Invariant.installed_verify
    (Invariant.reachable_layout init.1 prev).1 pc act.edge dest
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  obtain ⟨_,_,_,run,has,bound⟩ := Notice.selected act.norm h act.lab
    (who:=History.author) (menu:=hostMenu) (by rw [row];rfl)
  obtain ⟨_,bound',same⟩ := h.values
  cases Except.ok.inj (bound'.symm.trans leg.bound)
  obtain ⟨_,tagRead,put⟩ := leg.write (k:="openingKey") (x:=Flow.x.first)
    (by rw [row];exact host_checks.2.2.2.1)
  rw [Progress.view,Rule.Source.actual_view leg.mem,←same,bound] at tagRead
  rcases menu_stamp dec init prev pc seat rest other cycle run has with ⟨_,eq⟩|⟨k,area,eq,stamp⟩
  · rw [eq,Flow.x,E.first,eval.eq_4,Casting.v,eval.eq_2] at tagRead
    cases tagRead
    cases Option.some.inj (read.symm.trans put)
    exact absurd valid (by simp [hostCodes])
  rw [eq,Flow.x,E.first,eval.eq_4,Casting.v,eval.eq_2] at tagRead
  cases tagRead
  cases Option.some.inj (read.symm.trans put)
  obtain ⟨_,value,attach⟩ := leg.write (k:="attachment") (x:=fromMenu) (by rw [row];decide +kernel)
  rw [Progress.view,Rule.Source.actual_view leg.mem,←same,bound,eq,menu_area stamp.1] at value
  cases value
  exact ⟨k,area,stamp,fresh,put,attach⟩

end Joint.ModuleSupport.Delta.StartRound
