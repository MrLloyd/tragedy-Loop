import Rules.FriendlyProgressMove
import Rules.ProgressRows
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

theorem pick_one {s k n}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt k)
    (rows : named k = [n]) (g : n.guard = .b true)
    (use : Active program s n → Usable program s n)
    (out : Active program s n → Connections program s n) :
    Progress program s := by
  apply by_node v full pc (decided_single rows g)
  · intro q eq act
    have h : q ∈ named k := List.mem_filter.mpr ⟨act.1,beq_iff_eq.mpr eq⟩
    rw [rows,List.mem_singleton] at h
    subst q; exact use act
  · intro q eq act
    have h : q ∈ named k := List.mem_filter.mpr ⟨act.1,beq_iff_eq.mpr eq⟩
    rw [rows,List.mem_singleton] at h
    subst q; exact out act

/-- 先分结束与继续。前者对期满要求取补，后者对御神木取补。
    四条边任意输入上恰有一个出口。 -/
theorem connect_six {p s n} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (branch : n.effect.exits = sixExits) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have ok (g d) (m : (g,d) ∈ sixExits) :
      ∃ b, eval p.library (restrict p.schema n.point (snapshot s)) env g = .ok (.b b) := by
    rw [← branch] at m
    obtain ⟨v,run,typed⟩ := checked_eval checked full fit (checked.exits.2 g d m).1
    obtain ⟨b,rfl⟩ := typed_bit typed
    exact ⟨b,run⟩
  obtain ⟨q,first⟩ := ok _ _ (List.mem_cons_self ..)
  obtain ⟨r,third⟩ := ok _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [both,eval.eq_6] at first
  obtain ⟨val,ended,rest⟩ := ok_bind first
  cases val <;> try contradiction
  rename_i b
  unfold ExitReady exits
  rw [branch,sixExits]
  cases b
  · rw [and_left _ ended] at third
    change eval _ _ _ isTree = _ at third
    cases r <;> simp only [List.filter_cons,List.filter_nil,both,no,eval.eq_6,eval.eq_4,
      ended,third,E.b,eval.eq_1] <;> exact ⟨_,_,rfl,trivial⟩
  · change eval _ _ _ (f "eventEnd") = _ at rest
    cases q <;> simp only [List.filter_cons,List.filter_nil,both,no,eval.eq_6,eval.eq_4,
      ended,rest,E.b,eval.eq_1] <;> exact ⟨_,_,rfl,trivial⟩

theorem six_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "六友好") : Progress program s := by
  apply pick_one (n := slot 0) v full pc rfl rfl
  · intro _
    exact usable_select (who := ownerGroup) (x := expr "G7.第六阶段") rfl positive_one (sixPositive _)
  · intro a
    exact connect_six v full a.1 rfl

theorem pick_many {s k ns}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt k)
    (rows : named k = ns) (d : Decided program s k)
    (proof : ∀ n ∈ ns, Active program s n → Usable program s n ∧ Connections program s n) :
    Progress program s := by
  have hit : ∀ n : Node, n.key = k → Active program s n → n ∈ ns := by
    intro n eq a
    rw [← rows]
    exact List.mem_filter.mpr ⟨a.1,beq_iff_eq.mpr eq⟩
  exact by_node v full pc d (fun n e a => (proof n (hit n e a) a).1)
    (fun n e a => (proof n (hit n e a) a).2)

theorem respond_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "拒绝判定") : Progress program s := by
  have namedRows : named "拒绝判定" = [slot 3,slot 4] := by rfl
  apply pick_many v full pc namedRows (decided_pair v full namedRows rfl (.inl rfl))
  intro n m a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩
  · exact ⟨usable_select (who := History.author) (x := expr "G7.回应") rfl
      (strong_usable rfl) (replyPositive _),direct_connections v full a.1 rfl⟩

theorem activate_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "友好发动") : Progress program s := by
  have rows : named "友好发动" = [slot 5,slot 22,slot 24] := by rfl
  apply pick_many v full pc rows
    (decided_three (a := slot 24) (g := explicit "异界人") (h := explicit "异界人" 2)
      v full (.inr rows) ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)
  intro n m a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩

theorem continue_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "友好续行") : Progress program s := by
  apply pick_one (n := slot 9) v full pc rfl rfl
  · exact fun _ => usable_auto rfl
  · exact fun a => connect_first (xs := tailRules.dropLast) (last := "公开异规") v full a.1 rfl

theorem revive_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "友好复活") : Progress program s := by
  have rows : named "友好复活" = [slot 17,slot 18,slot 19] := by rfl
  apply pick_many v full pc rows
    (decided_three (g := empty atEnd) (h := needNew) v full (.inl rows) ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)
  intro n m a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩
  · exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩
  · refine ⟨usable_select (who := ownerGroup) (x := asLabels "复活" (singletonArgs atEnd)) rfl
      positive_one (Deal.Evidence.positive_collect (Deal.Evidence.positive_collect ?_)),
      direct_connections v full a.1 rfl⟩
    intro t e
    have act := a.2
    change yes (eval program.library (restrict program.schema (slot 19).point (snapshot s)) []
      (both (no (empty atEnd)) needNew)) = true at act
    have done : eval program.library (restrict program.schema (slot 19).point (snapshot s)) []
        (empty atEnd) = .ok (.b true) := by
      rw [empty,E.eq,eval.eq_5,E.size,eval.eq_4,e,E.n,eval.eq_1]
      simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]
    rw [and_left _ done] at act
    cases act

theorem inner_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "友好完成") : Progress program s := by
  have rows : named "友好完成" = [slot 37,slot 38] := by rfl
  apply pick_many v full pc rows (decided_pair v full rows rfl (.inl rfl))
  intro n m a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨usable_auto rfl, connect_first (xs := [(either puppet chorus,"友好触发死亡"),
      (triggers,"友好触发增加")]) (last := "友好巫师升槽") v full a.1 rfl⟩
  · exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩

theorem inner_wizard {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "友好巫师升槽") : Progress program s := by
  apply pick_one (n := slot 39) v full pc rfl rfl
  · exact fun _ => straight_usable rfl
  · exact fun a => connect_first (xs := [(wantsRise,"友好巫师提交"),(resumeOuter,"妹妹外层续成")])
      (last := "任意步尾") v full a.1 rfl

theorem outer_progress {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "妹妹外层完成") : Progress program s := by
  have rows : named "妹妹外层完成" = [slot 48,slot 49] := by rfl
  apply pick_many v full pc rows (decided_pair v full rows rfl (.inl rfl))
  intro n m a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨usable_auto rfl, connect_first (xs := [(either puppet chorus,"妹妹外层触发死亡"),
      (triggers,"妹妹外层触发增加")]) (last := "妹妹外层巫师升槽") v full a.1 rfl⟩
  · exact ⟨usable_auto rfl,direct_connections v full a.1 rfl⟩

theorem outer_wizard {s}
    (v : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (pc : s.pc = pcAt "妹妹外层巫师升槽") : Progress program s := by
  apply pick_one (n := slot 50) v full pc rfl rfl
  · exact fun _ => straight_usable rfl
  · exact fun a => connect_first (xs := [(wantsRise,"妹妹外层巫师提交")])
      (last := "任意步尾") v full a.1 rfl

def friendlyKeys := ["六友好","拒绝判定","友好发动","友好续行","友好复活",
    "友好完成","妹妹外层完成","友好巫师升槽","妹妹外层巫师升槽"]

theorem reachable_friendly {c first s k} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ friendlyKeys) : Progress program s := by
  have full := (Invariant.reachable_layout init reachable).1
  simp only [friendlyKeys,List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six_progress verified full pc
  · exact respond_progress verified full pc
  · exact activate_progress verified full pc
  · exact continue_progress verified full pc
  · exact revive_progress verified full pc
  · exact inner_progress verified full pc
  · exact outer_progress verified full pc
  · exact inner_wizard verified full pc
  · exact outer_wizard verified full pc

end Rule.Friendly.Evidence
