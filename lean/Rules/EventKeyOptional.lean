import Rules.EventKeyWritten
namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Invariant
set_option maxRecDepth 9000
set_option maxHeartbeats 600000

theorem came_from {lib s env x y z a} (ok : eval lib s env (.cond a x y) = .ok z) :
    (eval lib s env a = .ok (.b true) ∧ eval lib s env x = .ok z) ∨
    (eval lib s env a = .ok (.b false) ∧ eval lib s env y = .ok z) := by
  rw [eval.eq_6] at ok
  obtain ⟨v,g,r⟩ := ok_bind ok
  cases v <;> try contradiction
  rename_i b
  cases b
  · exact .inr ⟨g,r⟩
  · exact .inl ⟨g,r⟩

theorem excludes_other {lib s env k} (ne : k ≠ "能力")
    (act : eval lib s env Round.isAct = .ok (.b true))
    (other : eval lib s env (Flow.x.first.eq (txt k)) = .ok (.b true)) : False := by
  obtain ⟨_,_,a,x,e⟩ := Event.Bound.bin_result act
  obtain ⟨_,_,b,y,f⟩ := Event.Bound.bin_result other
  cases Except.ok.inj (a.symm.trans b)
  rw [txt,E.key,eval.eq_1] at x y
  cases x;cases y
  simp [Binary.apply] at e f
  exact ne (V.key.inj (f.symm.trans e)).2

theorem both_left {lib s env a b}
    (test : eval lib s env (both a b) = .ok (.b true)) : eval lib s env a = .ok (.b true) := by
  rcases came_from test with ⟨yes,_⟩ | ⟨_,no⟩
  · exact yes
  rw [E.b,eval.eq_1] at no
  cases no

theorem produced {s env ids count bag u v}
    (data : Frozen s ids count)
    (freshSerial : eval Round.program.library s env Stock.nowId = .ok v)
    (serial : u.now.lookup "serial" = some v)
    (look : u.now.lookup "deathRequests" = some bag)
    (ok : Tagged (.n (fresh ids count)) stampPath bag) : Associated u := by
  rw [fresh_exact data] at freshSerial
  cases freshSerial
  exact associated look ok (by intro a h;right;rw [nat,serial];exact h)

theorem special_write {s u n l env g dst}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (quiet : n.node.key ∉ liveKeys → NoClaims s)
    (guard : eval Round.program.library (view (snapshot s)) (env ++ n.env) g = .ok (.b true))
    (info : special n.node g dst = true) :
    NoClaims u ∨ (active dst = true ∧ Associated u) := by
  simp only [special,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at info
  obtain ⟨⟨inactive,fixed⟩,cases⟩ := info
  rcases cases with ⟨⟨serial,w⟩,guards⟩ | ⟨⟨⟨serial,w⟩,blank⟩,guards⟩
  · obtain ⟨mid,ids,_,d⟩ := layer full m run bound (Agree.containsWrite_mem w)
    obtain ⟨_,e,look⟩ := d.after _ _ (Agree.containsWrite_mem w)
    obtain ⟨_,e',num⟩ := d.after _ _ (Agree.containsWrite_mem serial)
    rcases came_from e with ⟨act,a⟩ | ⟨_,preserved⟩
    · rw [firstSerial,Death.eval_cond act] at e'
      refine .inr ⟨?_,produced d.frozen e' num look (action_tagged d.frozen a)⟩
      have old := (Agree.act_fixed _ (view (snapshot s)) _ _).trans act
      rcases guards with ((active|f)|h)|j
      · exact active
      · rw [sameE_eq f] at guard
        exact False.elim (excludes_other (k := "友好") (by decide) old guard)
      · rw [sameE_eq h] at guard
        exact False.elim (excludes_other (k := "结束") (by decide) old (both_left guard))
      · rw [sameE_eq j] at guard
        exact False.elim (excludes_other (k := "结束") (by decide) old (both_left guard))
    · left
      have none := quiet (by intro h;rw [List.contains_iff_mem.mpr h] at inactive;contradiction)
      have access : grant Round.program.schema 310 .now "deathRequests" = some Death.bagTy :=
        by decide +kernel
      rw [f,eval.eq_3,readAt,view,restrict,visible_lookup access,d.priorField _ fixed] at preserved
      rw [NoClaims,items,look,← need_hit preserved]
      exact none
  · obtain ⟨mid,ids,_,d⟩ := layer full m run bound (Agree.containsWrite_mem w)
    rw [← d.empty blank] at guard
    obtain ⟨_,e,look⟩ := d.after _ _ (Agree.containsWrite_mem w)
    obtain ⟨_,e',num⟩ := d.after _ _ (Agree.containsWrite_mem serial)
    rcases came_from e with ⟨act,a⟩ | ⟨_,day⟩
    · refine .inr ⟨?_,produced d.frozen (either_yes (.inl act) e') num look (action_tagged d.frozen a)⟩
      rcases guards with yes|g'
      · exact yes
      rw [sameE_eq g'] at guard
      exact False.elim (excludes_other (k := "结束") (by decide) act (both_left guard))
    rcases came_from day with ⟨over,loss⟩ | ⟨_,empty⟩
    · refine .inr ⟨?_,produced d.frozen (either_yes (.inr over) e') num look
        (current_tagged d.frozen (by decide +kernel) loss)⟩
      rcases guards with yes|g'
      · exact yes
      rw [sameE_eq g'] at guard
      have conflict := absent_of_no (both_right guard)
      rw [over] at conflict
      cases conflict
    · rw [Death.empty,E.empty,eval.eq_1] at empty
      cases empty
      exact .inl (by rw [NoClaims,items,look])

end Rule.Source
