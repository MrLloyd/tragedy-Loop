import Rules.ProgressSeat
import Rules.EventProgressTruth

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

theorem member_trace {lib s env query x item v}
    (left : eval lib s env x = .ok item)
    (run : eval lib s env (query.has x) = .ok (.b v)) :
    ∃ out, eval lib s env query = .ok out ∧ (Has item out ↔ v = true) := by
  rw [E.has,eval.eq_5,left] at run
  obtain ⟨result,hit,q⟩ := ok_bind run
  refine ⟨result,hit,?_⟩
  obtain ⟨a,e,u⟩ := ok_bind q
  cases e
  cases result <;> try contradiction
  rw [Binary.apply] at u
  cases u
  constructor
  · rintro ⟨_,_,_,e,m⟩
    cases e
    exact List.contains_iff_mem.mpr m
  · exact fun seen => ⟨_,_,_,rfl,List.contains_iff_mem.mp seen⟩

theorem missing_hero {lib s env out p}
    (who : p ∈ ["0","1","2"])
    (ev : eval lib s env Finale.eligibility = .ok out)
    (lacks : ¬Has (.key "席" p) out) :
    ∃ tail denied, eval lib s tail (expr "LL.背叛") = .ok denied ∧ Has (.key "席" p) denied := by
  obtain ⟨a,xs,ys,src,r,forward,_⟩ := flat_trace ev
  rw [Finale.heroes,klist,eval.eq_1] at src
  cases src
  obtain ⟨vs,⟨prev,k,t,produced⟩,sub⟩ := forward _ (List.mem_map.mpr ⟨p,who,rfl⟩)
  obtain ⟨guard,h⟩ := cond_bit produced
  cases guard
  · have val : eval lib s (("主人公席", V.key "席" p)::("累计.主人公席",prev)::env)
        (v "主人公席") = .ok (.key "席" p) := by rw [v,eval.eq_2]; rfl
    have yes := Event.Evidence.flip_exact (b := (expr "LL.背叛").has (v "主人公席")) (.inl rfl) h
    obtain ⟨_,e,m⟩ := member_trace val yes
    exact ⟨_,_,e,m.mpr rfl⟩
  · rw [Death.eval_cond h] at produced
    simp [E.one,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at produced
    exfalso
    apply lacks
    refine ⟨_,_,_,r,sub ?_⟩
    rw [← produced.2.2]
    exact List.mem_singleton_self _

theorem denied_implies {lib s env out p i xs y rest}
    (numbered : (p,i) ∈ index)
    (letters : s.now.lookup "letters" = some (Texts xs))
    (main : s.now.lookup "y" = some y)
    (other : s.now.lookup "x" = some (.many .seq ruleT rest))
    (ev : eval lib s env Finale.excluded = .ok out)
    (seen : Has (.key "席" p) out) :
    Ineligible xs (y::rest) i := by
  obtain ⟨guard,h⟩ := cond_bit ev
  unfold Finale.excluded Finale.excludedAt at ev
  rw [Death.eval_cond h] at ev
  cases guard
  · simp [E.empty,eval.eq_1] at ev
    cases ev
    obtain ⟨_,_,_,eq,m⟩ := seen
    cases eq
    contradiction
  · rw [if_pos rfl] at ev
    obtain ⟨a,rows,ys,src,r,_,back⟩ := flat_trace ev
    obtain ⟨_,_,_,eq,m⟩ := seen
    rw [r] at eq
    cases eq
    obtain ⟨x,found,vs,⟨_,_,_,born⟩,owns⟩ := back _ m
    obtain ⟨_,_,_,fromIndex,member,test⟩ := keep_witness src (x := x) ⟨_,_,_,rfl,found⟩
    rw [Finale.indexed,eval.eq_1] at fromIndex
    cases fromIndex
    obtain ⟨q,j,hq,rfl⟩ := index_mem member
    simp [E.one,E.first,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,atSeat,
      Bind.bind,Except.bind,Unary.apply] at born
    rw [← born.2.2,List.mem_singleton] at owns
    cases owns
    rw [index_unique numbered hq]
    exact test_excludes letters main other test

def qualifiedLib := after Round.program.library "LL.资格"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem qualify_links :
    Linked Round.program.library "LL.资格" "_单位" Finale.eligibility ∧
    Linked qualifiedLib "LL.背叛" "_单位" Finale.excluded :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem eligibility_ne {s env xs y rest out}
    (letters : s.now.lookup "letters" = some (Texts xs))
    (main : s.now.lookup "y" = some y)
    (other : s.now.lookup "x" = some (.many .seq ruleT rest))
    (latin : Latin xs) (survive : SomeHero (y::rest))
    (run : eval Round.program.library s env (expr "LL.资格") = .ok out) :
    ∃ p, Has (.key "席" p) out := by
  rw [unit_call qualify_links.1] at run
  obtain ⟨p,i,mem,ok⟩ := survivor_seat latin survive
  refine ⟨p,Classical.byContradiction ?_⟩
  intro lacks
  have who : p ∈ ["0","1","2"] := by
    simp [index] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  obtain ⟨tail,denied,hit,seen⟩ := missing_hero who run lacks
  change eval qualifiedLib s tail (expr "LL.背叛") = .ok denied at hit
  rw [unit_call qualify_links.2] at hit
  exact ok (denied_implies mem letters main other hit seen)

end Rule.Progress
