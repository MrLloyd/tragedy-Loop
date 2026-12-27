import Rules.FriendlyReviewThree

namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def Old (s : State) := s.now.lookup "friendRejected" = some (.null refusalT) ∨
  ∃ i key, i < s.log.length ∧ s.now.lookup "friendRejected" = some (.just (.pair (.n i) key))

theorem base {c first} (init : Flow.beginGame program Round.extra c = .ok first) : Old first := by
  unfold Flow.beginGame at init
  obtain ⟨r,legal,init⟩ := ok_bind init
  obtain ⟨_,_,init⟩ := ok_bind init
  obtain ⟨_,installed,init⟩ := ok_bind init
  cases init
  have shape := ((Casting.legal_iff c r).mp legal).2.1
  simp only [Casting.compatibleRow,Bool.and_eq_true,beq_iff_eq] at shape
  have skip : r.lookup "friendRejected" = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p m
    have first : p.1 ∈ Casting.layout.map Prod.fst := by
      rw [← shape.1]
      simp only [List.map_map,Function.comp_def]
      exact List.mem_map.mpr ⟨p,m,rfl⟩
    exact bne_iff_ne.mpr (fun eq => (by decide : "friendRejected" ∉ Casting.layout.map Prod.fst)
      (eq ▸ first))
  have permit : allow program.schema 0 "friendRejected" = none := by decide +kernel
  left
  apply ((install_frame installed).2.2 "friendRejected" (.inr permit)).trans
  simp only [List.lookup_append,skip,Option.or]
  rfl

theorem cond_value {lib s env c t f r} (run : eval lib s env (.cond c t f) = .ok r) :
    ∃ b, eval lib s env c = .ok (.b b) ∧ eval lib s env (if b then t else f) = .ok r := by
  rw [eval.eq_6] at run
  obtain ⟨_,e,x⟩ := ok_bind run
  split at x <;> try contradiction
  rename_i flag
  refine ⟨_,e,?_⟩
  split at x <;> rename_i test <;> simp only [test] at x ⊢ <;> exact x

theorem dated {s : State} {lib env pt v}
    (run : eval lib (atPoint s pt) env refused = .ok v) :
    ∃ a b, v = .just (.pair (.n s.log.length) (a.pair b)) ∧
      eval lib (atPoint s pt) env actorSeat = .ok a ∧ eval lib (atPoint s pt) env active = .ok b := by
  rw [refused,eval.eq_4] at run
  obtain ⟨_,raw,stamp⟩ := ok_bind run
  cases stamp
  rw [E.pair,eval.eq_5] at raw
  obtain ⟨_,when,rest⟩ := ok_bind raw
  obtain ⟨_,args,pair⟩ := ok_bind rest
  cases pair
  rw [E.size,eval.eq_4] at when
  obtain ⟨_,col,count⟩ := ok_bind when
  rw [eval.eq_3] at col
  obtain ⟨_,_,eq,len,_⟩ := values col
  subst_vars
  cases count
  simp only [atPoint,restrict,snapshot,List.length_map] at len
  rw [E.pair,eval.eq_5] at args
  obtain ⟨a,owner,args⟩ := ok_bind args
  obtain ⟨b,term,args⟩ := ok_bind args
  cases args
  exact ⟨a,b,by rw [len],owner,term⟩

theorem old_if {s n u l env r}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (pre : n.node.effect.pre = []) (patch : n.node.effect.patch = acceptPatch r)
    (point : n.node.point = 201) :
    u.now.lookup "friendRejected" = s.now.lookup "friendRejected" ∨
      ∃ key, u.now.lookup "friendRejected" = some (.just (.pair (.n s.log.length) key)) := by
  have write : ("friendRejected",E.cond r refused (f "friendRejected")) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨v,e,lookup⟩ := simple_lookup run bound pre write
  obtain ⟨b,_,value⟩ := cond_value e
  cases b
  · left
    have vis : grant program.schema n.node.point .now "friendRejected" = some (.opt refusalT) := by
      rw [point]; decide +kernel
    simp only [Bool.false_eq_true,if_false,f,eval.eq_3,readAt] at value
    exact lookup.trans ((need_hit value).symm.trans (visible_lookup vis _))
  · obtain ⟨a,b,eq,_⟩ := dated (s := s) (pt := n.node.point) (if_pos rfl ▸ value)
    exact .inr ⟨a.pair b,by rw [lookup,eq]⟩

theorem last_edges :
    program.nodes.filter (fun n =>
      ((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "friendRejected") = [slot 3,slot 4] := rfl

theorem marker_step {s u l} (edge : step program s l = .ok u) :
    u.now.lookup "friendRejected" = s.now.lookup "friendRejected" ∨
    ∃ key, u.now.lookup "friendRejected" = some (.just (.pair (.n s.log.length) key)) := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event run
  by_cases changed : "friendRejected" ∈ (n.node.effect.pre ++ n.node.effect.patch).map Prod.fst
  · have found : n.node ∈ [slot 3,slot 4] := by
      rw [← last_edges]
      exact List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr changed⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with e|e
    · let opts := expr "G7.回应"
      exact old_if (r := (Casting.get (nth opts) (act "")).first.eq (txt "拒绝"))
        run bound (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
    · exact old_if (r := declined) run bound (by rw [e];rfl) (by rw [e];rfl) (by rw [e];rfl)
  · exact .inl (untouched run changed)

theorem old {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) : Old s := by
  induction reachable with
  | initial => exact base init
  | @extend s u l prior edge ih =>
    obtain ⟨_,_,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,_,append⟩ := executed_event run
    have larger : s.log.length < u.log.length := by rw [append]; simp
    rcases marker_step edge with same|⟨k,changed⟩
    · rw [Old,same]
      exact ih.imp_right fun ⟨i,key,lt,read⟩ => ⟨i,key,Nat.lt_trans lt larger,read⟩
    · exact .inr ⟨_,k,larger,changed⟩

theorem old_marker {s : State} (h : Old s) {r : Row}
    (same : r.lookup "friendRejected" = s.now.lookup "friendRejected") :
    Marker r s.log.length none := by
  simp only [Marker,same]
  exact h.imp_right fun ⟨i,key,lt,read⟩ => ⟨i,key,Nat.ne_of_lt lt,read⟩

end Rule.Friendly.Evidence.Log
