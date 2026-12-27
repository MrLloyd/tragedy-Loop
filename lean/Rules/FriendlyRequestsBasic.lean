import Rules.FriendlyRequestsTransfer

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem simple {lib s env e k n ys z}
    (place : eval lib s env e = .ok (.key "位置" z))
    (listed : Place s.now (.key "位置" z)) (kind : plain (.key "种类" k))
    (run : eval lib s env (Stock.value e (token k) n) = .ok (cells ys)) :
    Certified s.now (cells ys) := by
  intro x hx
  obtain ⟨_,_,p,_,rfl⟩ := Agree.pair_run (Agree.one_run run hx)
  obtain ⟨_,_,pos,name,rfl⟩ := Agree.pair_run p
  rw [place] at pos
  cases pos
  rw [token,E.key,eval.eq_1] at name
  cases name
  rintro _ _ eq _ _ h
  cases eq;cases h
  exact ⟨listed,kind⟩

theorem ordinary {s lib env k z post ps token n ys}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : First (Invariant.entities s.now) ps)
    (kind : plain (.key "种类" token))
    (run : eval lib s env (Stock.add victim token n) = .ok (cells ys)) :
    Certified s.now (cells ys) := by
  obtain ⟨a,member,pos⟩ := first_card roster link scope use legal
  exact simple pos (.inl (site_member member)) kind run

theorem superior {s lib env k z post ps ys}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : Power (Invariant.entities s.now) ps)
    (run : eval lib s env (tokenMove victim (param 1)) = .ok (cells ys)) :
    Certified s.now (cells ys) := by
  obtain ⟨a,kind,m,option,rfl⟩ := legal
  obtain ⟨_,member,pos⟩ := first_card roster link scope use ⟨a,[word kind],m,rfl⟩
  have which : eval lib s env (param 1) = .ok (word kind) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl
  have token := decode_token (by decide +kernel) which ((by decide : ["希","绝"] ⊆ kinds) option)
  intro x hx
  obtain ⟨_,_,p,_,rfl⟩ := Agree.pair_run (Agree.one_run run hx)
  obtain ⟨_,_,place,name,rfl⟩ := Agree.pair_run p
  rw [pos] at place
  cases place
  rw [token] at name
  cases name
  rintro _ _ eq _ _ h
  cases eq;cases h
  refine ⟨.inl (site_member member),?_⟩
  rcases List.mem_cons.mp option with rfl|last
  · rfl
  · cases List.mem_singleton.mp last;rfl

theorem media_pos {s lib env k z post ps ys}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : News (Invariant.entities s.now) ps)
    (run : eval lib s env (Stock.value (asPos (param 0)) (token "密") (.n 1)) = .ok (cells ys)) :
    Certified s.now (cells ys) := by
  obtain ⟨a,m,rfl⟩ := legal
  have which : eval lib s env (param 0) = .ok (word a) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl
  have site : Place s.now (.key "位置" a) :=
    m.imp site_member (fun h => List.mem_map_of_mem h)
  refine simple ?_ site (by decide) run
  have labels : eval lib s env (Finale.texts "地" boards) =
      .ok (.many .seq Casting.textT (boardNames.map word)) := by
    have map : boardNames.map word = boardNames.flatMap (fun name => [word name]) := rfl
    rw [Finale.texts,collect,map]
    apply flat_rows (encode := V.key "区域") (xs := boardNames) (a := areaT)
      (by rw [boards,eval.eq_1];rfl)
    intro name _ prev
    refine ⟨Casting.textT,?_⟩
    simp only [E.one,text,v,eval.eq_4,eval.eq_2];rfl
  have flag : eval lib s env ((Finale.texts "地" boards).has (param 0)) =
      .ok (.b (boardNames.contains a)) := by
    rw [E.has,Death.eval_at_bin .member labels which,Binary.apply]
    apply congrArg
    apply congrArg
    exact Bool.eq_iff_iff.mpr (by simp [word])
  rw [asPos,Death.eval_cond flag]
  split
  · rename_i found
    have mem := List.contains_iff_mem.mp found
    have src : eval lib s env (E.cat boards (Flow.grantOne (area "远方"))) =
        .ok (.many .seq areaT ((boardNames ++ ["远方"]).map (V.key "区域"))) := by
      rw [E.cat,eval.eq_5,boards,eval.eq_1,Flow.grantOne,E.one,eval.eq_4,area,E.key,eval.eq_1];rfl
    apply area_value (by decide +kernel) _ mem
    unfold asArea
    refine converts (by decide) (by decide +kernel) which src
      (show eval lib s env (area "") = .ok (.key "区域" "") by rw [area,E.key,eval.eq_1];rfl)
      ?_ (List.mem_map_of_mem (List.mem_append_left _ mem))
    intro x h
    obtain ⟨name,_,rfl⟩ := List.mem_map.mp h
    exact ⟨name,rfl⟩
  · rename_i absent
    exact decoded_place link roster scope (by decide +kernel) (by decide +kernel) which
      (m.resolve_right (fun z => absent (List.contains_iff_mem.mpr z)))

end Rule.Ledger.Friend
