import Protagonist.ModuleRoundDues

/-! 学者项只在自身的因果线数量之外单列一笔可选不安。以真实输入求值，
    不把菜单中未选分支或其他角色混入结算。 -/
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
variable {xs : List String} {val out : V}

def scholarGifts (args : List V) (kind : String) :=
  if args.contains (.key "文本" kind) then [Ledger.row (("学者",kind),1)] else []

theorem scholar_eval (args : List V) (ty : Ty) :
    eval lib snap (("输入",.pair (.key "文本" "轮初强制") (.many .seq ty args))::env)
      initialRequests.2 = .ok (.many .seq countT (scholarItems.flatMap (scholarGifts args))) := by
  refine flat_eval (t:=tokenT) (pack:=V.key "种类") (xs:=scholarItems) (by decide)
    (by rw [klist,eval.eq_1];rfl) ?_
  intro k _ vs
  let ctx := ("种",V.key "种类" k)::("累计." ++ "种",V.many .seq countT vs)::
    ("输入",V.pair (.key "文本" "轮初强制") (.many .seq ty args))::env
  have test : eval lib snap ctx (Flow.x.second.has (Deal.text (Casting.v "种"))) =
      .ok (.b (args.contains (.key "文本" k))) := by
    rw [E.has,eval.eq_5,E.second,eval.eq_4,Deal.text,eval.eq_4,Flow.x,Casting.v,eval.eq_2,eval.eq_2]
    rfl
  have who : eval lib snap ctx (fromCard (Casting.card "学者")) =
      .ok (.key "位置" "学者") :=
    Ledger.card_value (by decide) (by rw [Casting.card,E.key,eval.eq_1];rfl) (by decide)
  rw [iter,eval_cond test,scholarGifts]
  split
  · rw [Stock.value,E.one,eval.eq_4,E.pair,eval.eq_5,E.pair,eval.eq_5,who,
      Casting.v,eval.eq_2,E.n,eval.eq_1]
    rfl
  · rw [Stock.noCounts,E.empty,eval.eq_1];rfl

def AllowedPanic (g : Input) (e : Section) (c : String) (n : Nat) :=
  n = wanted g e c ∨ c = "学者" ∧ n = wanted g e c + 1

theorem scholar_sum (c : String) (args : List V) :
    sumFor c (.many .seq countT (scholarItems.flatMap (scholarGifts args))) =
      if c = "学者" ∧ args.contains (.key "文本" "不安") then 1 else 0 := by
  simp only [sumFor,scholarItems,List.flatMap_cons,List.flatMap_nil,sum_append]
  cases one : args.contains (.key "文本" "友") <;>
   cases two : args.contains (.key "文本" "不安") <;>
    cases three : args.contains (.key "文本" "密") <;>
     simp only [scholarGifts,one,two,three,if_true,if_false,Bool.false_eq_true] <;> simp [quantity,Ledger.row,Ledger.code,eq_comm]

theorem allowance (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (b : Sheet root s u a e) (first : Passed root u y "轮初强制")
    {plus : List Ledger.Count} (added : y.now.lookup "adds" = some (Ledger.cells plus))
    {c : String} (live : c ∈ e.start.post.living) :
    AllowedPanic g e c (Ledger.measure (c,"不安") plus) := by
  obtain ⟨_,inputs⟩ := open_inputs dec init b
  obtain ⟨prev,n,_,_,act,key⟩ := first
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
  have rows : n.node ∈ Rule.Progress.rows "轮初强制" := List.mem_filter.mpr ⟨leg.mem,beq_iff_eq.mpr key⟩
  change n.node ∈ [Rule.Progress.row "轮初强制" 0,Rule.Progress.row "轮初强制" 1] at rows
  rw [←sum_cells]
  rcases List.mem_cons.mp rows with left|right
  · obtain ⟨_,read,put⟩ := leg.write (k:="adds") (x:=openingRequests)
      (by rw [left];decide +kernel)
    rw [Progress.view,Rule.Source.actual_view leg.mem] at read
    cases Option.some.inj (put.symm.trans added)
    obtain ⟨_,_,sum⟩ := inputs.requested read live
    exact .inl sum
  have row := List.mem_singleton.mp right
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  obtain ⟨_,_,_,run,has,bound⟩ := Notice.selected act.norm h act.lab
    (who:=History.author) (menu:=startingMenu) (by rw [row];rfl)
  obtain ⟨ty,args,_,rfl,_⟩ := inputs.selection run has
  obtain ⟨_,bound',same⟩ := h.values
  cases Except.ok.inj (bound'.symm.trans leg.bound)
  obtain ⟨_,read,put⟩ := leg.write (k:="adds") (x:=openingRequests.cat initialRequests.2)
    (by rw [row];decide +kernel)
  rw [Progress.view,Rule.Source.actual_view leg.mem,←same,bound] at read
  cases Option.some.inj (put.symm.trans added)
  obtain ⟨_,_,prior,benefit,result⟩ := sum_result c read
  obtain ⟨_,_,total⟩ := inputs.requested prior live
  rw [scholar_eval] at benefit
  cases benefit
  rw [Ledger.cells,result,total,scholar_sum]
  split
  · rename_i yes;exact .inr ⟨yes.1,rfl⟩
  · exact .inl rfl

end Joint.ModuleSupport.Delta.StartRound
