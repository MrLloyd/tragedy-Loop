import Protagonist.ModuleRoundCards

/-! 将真实轮初增加请求按角色的不安格求和。黑猫与亲友项不会写入该格。 -/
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


def quantity (a : String) : V → Nat
  | .pair (.pair (.key _ x) (.key _ k)) (.n n) =>
      if (x,k) = (a,"不安") then n else 0
  | _ => 0

def sumFor (a : String) : V → Nat
  | .many _ _ payloads => (payloads.map (quantity a)).sum
  | _ => 0

theorem sum_cells (a : String) (rows : List Ledger.Count) :
    sumFor a (Ledger.cells rows) = Ledger.measure (a,"不安") rows := by
  simp only [sumFor,Ledger.cells,List.map_map,Ledger.measure]
  rfl

theorem sum_append (a : String) (xs ys : List V) :
    ((xs ++ ys).map (quantity a)).sum =
      (xs.map (quantity a)).sum + (ys.map (quantity a)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem sum_result (a : String) {x y : E} {ty : Ty} {ys : List V}
    (run : eval lib snap env (x.cat y) = .ok (.many .seq ty ys)) :
    ∃ left right, eval lib snap env x = .ok left ∧ eval lib snap env y = .ok right ∧
      sumFor a (.many .seq ty ys) = sumFor a left + sumFor a right := by
  obtain ⟨l,r,read,other,ap⟩ := Event.Bound.bin_result run
  refine ⟨_,_,read,other,?_⟩
  cases l <;> try contradiction
  case many k ty xs =>
    cases r <;> try contradiction
    cases k <;> cases ap
    exact sum_append a _ _

theorem sum_clear (a : String) (clear : ∀ row, Has row out → quantity a row = 0) : sumFor a out = 0 := by
  cases out <;> try rfl
  case many k ty xs =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change quantity a x + sumFor a (.many k ty xs) = 0
      rw [clear x ⟨_,_,_,rfl,List.mem_cons_self ..⟩,Nat.zero_add]
      apply ih
      rintro row ⟨_,_,_,eq,m⟩
      cases eq
      exact clear _ ⟨_,_,_,rfl,.tail _ m⟩

theorem incompatible (a : String) {x v : V} :
    quantity a (.pair (.pair x (.key "种类" "友")) v) = 0 := by
  cases x <;> try rfl
  case key k c =>
    cases v <;> try rfl
    simp [quantity]

def friends := flat "开轮卡" restoredFriends countT (Stock.add atOpen "友" 1)
def karmicAdds := flat "开轮卡" karmic countT (Stock.add atOpen "不安" 2)

theorem no_friend (a : String) (run : eval lib snap env friends = .ok out) : sumFor a out = 0 := by
  apply sum_clear
  rintro x ⟨_,_,_,rfl,mem⟩
  obtain ⟨_,_,_,_,eq,_,back⟩ := flat_trace run
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,single⟩,inside⟩ := back x mem
  obtain ⟨_,_,key,_,rfl⟩ := Agree.pair_run
    (Agree.one_run single (y:=x) ⟨_,_,_,rfl,inside⟩)
  obtain ⟨_,_,_,kind,rfl⟩ := Agree.pair_run key
  rw [token,E.key,eval.eq_1] at kind
  cases kind
  exact incompatible a

theorem no_cat (a : String) (run : eval lib snap env initialRequests.1 = .ok out) : sumFor a out = 0 := by
  rcases Event.Bound.cond_result run with yes|no
  · simp only [Stock.value,pos,token,E.key,E.n,E.one,E.pair,eval.eq_5,eval.eq_4,eval.eq_1] at yes
    cases yes
    change quantity a (.pair (.pair (.key "位置" "神社") (.key "种类" "密")) (.n 1)) + 0 = 0
    simp [quantity]
  · rw [Stock.noCounts,E.empty,eval.eq_1] at no;cases no;rfl


theorem sum_lift {x y : V} (a : String) {ty : Ty} {vs : List V}
    (ap : Binary.append.apply (.many .seq ty vs) x = .ok y) :
    sumFor a y = sumFor a (.many .seq ty vs) + sumFor a x := by
  cases x <;> try contradiction
  cases ap
  exact sum_append a _ _

def hasKarma (g : Input) := g.p.x.contains "BTX.R6" || g.p.x.contains "BTX+.R6"
def owes (g : Input) (e : Section) (a : String) :=
  hasKarma g && 1 < e.start.post.cycle && 0 < e.start.prior.friendly a
def wanted (g : Input) (e : Section) (a : String) := if owes g e a then 2 else 0
def karmaRows (g : Input) (e : Section) (xs : List String) :=
  (xs.filter (owes g e)).map fun a => Ledger.row ((a,"不安"),2)

theorem OpenInputs.btx (h : OpenInputs g e snap xs) :
    eval program.library snap env (hasAny (f "x") ["BTX.R6","BTX+.R6"]) = .ok (.b (hasKarma g)) := by
  have no : eval program.library snap env (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1];rfl
  have yes := or_eval (owns_value h.extra "BTX.R6") (or_eval (owns_value h.extra "BTX+.R6") no)
  rw [Bool.or_false] at yes
  exact yes

theorem OpenInputs.karma (h : OpenInputs g e snap xs) :
    eval program.library snap env karmic = .ok (persons (xs.filter (owes g e))) := by
  apply keep_eval (xs:=xs) (pack:=V.key "卡") (f:=owes g e)
    (by decide) (h.live _) _ (by intros;rfl)
  intro c m vs
  let ctx := ("开轮卡",V.key "卡" c)::("累计." ++ "开轮卡",V.many .seq cardT vs)::env
  have arg : eval program.library snap ctx atOpen = .ok (.key "卡" c) := by
    rw [atOpen,Casting.v,eval.eq_2];rfl
  simp only [iter,every,List.foldr_cons,List.foldr_nil]
  rw [both,eval_cond (field_now h.prev.flag)]
  by_cases prior : 1 < e.start.post.cycle
  · obtain ⟨_,old⟩ := h.prev.later prior
    have friendly := old.friendly (h.valid c m) (by
      intro k member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl <;> decide +kernel) (by decide) arg
    have yes : eval program.library snap ctx (lt (.n 0) (prevF atOpen)) =
        .ok (.b (decide (0 < e.start.prior.friendly c))) := by
      rw [lt,eval_at_bin _ (show eval program.library snap ctx (.n 0) = .ok (.n 0) by
        rw [E.n,eval.eq_1];rfl) friendly]
      rfl
    simpa only [prior,owes,decide_eq_true,if_true,Bool.and_true] using
      and_eval h.btx (and_eval yes true_eval)
  · simp only [decide_eq_false prior,Bool.false_eq_true,if_false,owes,Bool.and_false,Bool.false_and,
      E.b,eval.eq_1];rfl

theorem OpenInputs.gifts (h : OpenInputs g e snap xs) :
    eval program.library snap env karmicAdds = .ok (.many .seq countT (karmaRows g e xs)) := by
  rw [karmaRows,List.map_eq_flatMap]
  refine flat_eval (pack:=V.key "卡") (xs:=xs.filter (owes g e)) (by decide) h.karma ?_
  intro c mem vs
  let ctx := ("开轮卡",V.key "卡" c)::("累计." ++ "开轮卡",V.many .seq countT vs)::env
  have arg : eval program.library snap ctx atOpen = .ok (.key "卡" c) := by
    rw [atOpen,Casting.v,eval.eq_2];rfl
  have who := Ledger.card_value (by decide) arg (h.valid _ (List.mem_filter.mp mem).1)
  rw [iter,Stock.add,Stock.value,E.one,eval.eq_4,E.pair,eval.eq_5,E.pair,eval.eq_5,who,
    token,E.key,eval.eq_1,E.n,eval.eq_1]
  rfl


theorem owed_sum (c : String) (l : List String) (nd : l.Nodup) :
    ((l.map (fun a => Ledger.row ((a,"不安"),2))).map (quantity c)).sum =
      if c ∈ l then 2 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.sum_cons,ih unique]
    by_cases eq : x = c
    · subst x;simp [quantity,Ledger.row,Ledger.code,fresh]
    · simp [quantity,Ledger.row,Ledger.code,eq,Ne.symm eq]

theorem OpenInputs.requested (h : OpenInputs g e snap xs)
    (run : eval program.library snap env openingRequests = .ok out)
    {c : String} (mem : c ∈ e.start.post.living) :
    ∃ rows, out = .many .seq countT rows ∧ sumFor c out = wanted g e c := by
  obtain ⟨left,_,cat,items,both⟩ := Event.Bound.bin_result run
  obtain ⟨_,_,friend,extra,combined⟩ := Event.Bound.bin_result items
  change eval _ _ _ karmicAdds = _ at extra;rw [h.gifts] at extra
  cases extra
  obtain ⟨_,_,_,_,rfl,_⟩ := flat_trace friend
  have rest := sum_lift c combined
  rw [no_friend c friend,Nat.zero_add] at rest
  have card := no_cat c cat
  have shape : ∃ rows, left = V.many .seq countT rows := by
    rcases Event.Bound.cond_result cat with yes|no
    · simp only [Stock.value,pos,token,E.key,E.n,E.one,E.pair,eval.eq_5,eval.eq_4,eval.eq_1] at yes
      cases yes;exact ⟨_,rfl⟩
    · rw [Stock.noCounts,E.empty,eval.eq_1] at no;cases no;exact ⟨[],rfl⟩
  obtain ⟨_,rfl⟩ := shape
  have result := sum_lift c both
  rw [card,Nat.zero_add,rest] at result
  have exact := owed_sum c (xs.filter (owes g e)) (List.Pairwise.filter _ h.distinct)
  simp only [List.mem_filter,h.same.symm.subset mem,true_and] at exact
  have value := result.trans exact
  cases combined
  cases both
  exact ⟨_,rfl,value⟩

end Joint.ModuleSupport.Delta.StartRound
