import Rules.ProgressLetters
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

def index : List (String × Nat) := [("0",0),("1",1),("2",2)]
def atSeat (s : String) (i : Nat) := V.pair (.key "席" s) (.n i)
def indexRows := index.map fun a => atSeat a.1 a.2
def requires := [("A","LL.R10"),("B","LL.R11"),("C","LL.R8")]

def Ineligible (xs : List String) (sel : List V) (i : Nat) :=
  ∃ a k, (a,k) ∈ requires ∧ xs[i]?.getD "" = a ∧ V.key "规则" k ∈ sel

theorem index_mem {x} (mem : x ∈ indexRows) :
    ∃ p i, (p,i) ∈ index ∧ x = atSeat p i := by
  obtain ⟨⟨p,i⟩,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,i,h,rfl⟩

theorem index_unique {p i j} (a : (p,i) ∈ index) (b : (p,j) ∈ index) : i = j := by
  simp [index] at a b
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at b <;> exact b.symm

theorem survivor_seat {xs sel} (latin : Latin xs) (survive : SomeHero sel) :
    ∃ p i, (p,i) ∈ index ∧ ¬Ineligible xs sel i := by
  rcases latin with rfl|present
  · refine ⟨"0",0,by decide,?_⟩
    simp [Ineligible,requires]
    intro a k m e
    subst a
    simp at m
  have all : (Finale.orders.map Prod.snd).all (fun row => ["A","B","C"].all
      (fun a => index.any (fun q => row[q.2]?.getD "" == a))) = true := by decide +kernel
  have slots := List.all_eq_true.mp (List.all_eq_true.mp all _ present)
  apply Classical.byContradiction
  intro none
  have each : ∀ a ∈ ["A","B","C"], ∃ k, (a,k) ∈ requires ∧ V.key "规则" k ∈ sel := by
    intro a ha
    obtain ⟨⟨p,i⟩,owner,hit⟩ := List.any_eq_true.mp (slots a ha)
    have denied : Ineligible xs sel i :=
      Classical.byContradiction (fun h => none ⟨p,i,owner,h⟩)
    obtain ⟨name,k,valid,letter,applies⟩ := denied
    have eq : name = a := letter.symm.trans (beq_iff_eq.mp hit)
    rw [eq] at valid
    exact ⟨k,valid,applies⟩
  have a := each "A" (by decide)
  have b := each "B" (by decide)
  have c := each "C" (by decide)
  simp [requires] at a b c
  exact survive ⟨a,b,c⟩

theorem some_witness {lib s env xs}
    (good : eval lib s env (someOf xs) = .ok (.b true)) :
    ∃ x ∈ xs, eval lib s env x = .ok (.b true) := by
  induction xs with
  | nil => rw [someOf,List.foldr_nil,E.b,eval.eq_1] at good; cases good
  | cons x xs ih =>
    change eval lib s env (either x (someOf xs)) = _ at good
    obtain ⟨b,h⟩ := cond_bit good
    cases b
    · rw [either,Death.eval_cond h,if_neg (by decide)] at good
      obtain ⟨y,m,e⟩ := ih good
      exact ⟨y,List.mem_cons_of_mem _ m,e⟩
    · exact ⟨x,List.mem_cons_self ..,h⟩

theorem letter_of {lib s env x p i xs} (card : eval lib s env x = .ok (atSeat p i))
    (letters : s.now.lookup "letters" = some (Texts xs)) :
    eval lib s env (Finale.letterOf x) = .ok (.key "文本" (xs[i]?.getD "")) := by
  simp only [Finale.letterOf,Casting.get,E.second,eval.eq_4,eval.eq_5,card,Finale.letters,
    field_now letters,Texts,atSeat,txt,E.key,eval.eq_1,Binary.apply,Unary.apply,
    List.getElem?_map,Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases xs[i]? <;> rfl

def exclusionTest :=
  let r := v "席与号"
  someOf (requires.map fun (a,k) =>
    both ((Finale.letterOf r).eq (txt a)) (selected.has (rule k)))

theorem test_excludes {lib s env p i xs y rest}
    (letters : s.now.lookup "letters" = some (Texts xs))
    (main : s.now.lookup "y" = some y)
    (other : s.now.lookup "x" = some (.many .seq ruleT rest))
    (run : eval lib s (("席与号",atSeat p i)::env) exclusionTest = .ok (.b true)) :
    Ineligible xs (y::rest) i := by
  obtain ⟨test,m,hit⟩ := some_witness run
  obtain ⟨⟨letter,k⟩,pair,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,has⟩ := checked_both hit
  obtain ⟨_,q,value⟩ := equal_values e
  have card : eval lib s (("席与号",atSeat p i)::env) (v "席与号") = .ok (atSeat p i) :=
    by rw [v,eval.eq_2]; rfl
  rw [letter_of card letters] at q
  rw [txt,E.key,eval.eq_1] at value
  cases value
  have same := (V.key.inj (Except.ok.inj q)).2
  refine ⟨letter,k,pair,same,?_⟩
  simp [selected,E.cat,E.one,E.has,rule,E.key,eval.eq_1,eval.eq_4,eval.eq_5,field_now main,
    field_now other,Binary.apply,Unary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,
    V.pack,arrange] at has
  exact List.mem_cons.mpr has

end Rule.Progress
