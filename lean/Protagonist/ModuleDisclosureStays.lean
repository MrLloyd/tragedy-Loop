import Protagonist.ModuleDisclosureClosed

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


variable {j : Lean.Json} {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {x : List String} {a m : String} {r : Read} {q : Query} {v : Joint.View}

theorem only_delta (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (run : execute Round.program s n l = .ok u) (seat : a ∈ who)
    (gain : (Received u a).count "临时工？" "友" ≠ (Received s a).count "临时工？" "友" + 2) :
    Recent (slice s a ms) := by
  obtain ⟨xs,ys,ks,front,last,_,_,_,q1,q2,e⟩ := displayed h init pre a
  have colEq : Received u a = (col a ms).foldl Panel.step (Received s a) := by
    rw [Received,h.recorded run,visible_record,List.foldl_append];rfl
  intro b mem z gift
  simp only [selfGift,Bool.and_eq_true,beq_iff_eq] at gift
  change b ∈ records (Received s a) _ (col a ms) at mem
  rw [colEq,e] at gain
  rw [e] at mem
  rw [delivered] at mem gain
  split at mem
  · rename_i eq
    rw [if_pos eq,List.foldl_append,List.foldl_append,q2.fold,q1.fold] at gain
    rw [records_append,records_append] at mem
    rcases List.mem_append.mp mem with m|m
    · rcases List.mem_append.mp m with m|m
      · exact no_panel q1 m gift.1.2
      · contradiction
    exact no_panel q2 m gift.1.2
  rename_i eq
  rw [if_neg eq] at gain
  have single (ns) : col a [⟨who,"盘面",ns⟩] = [canon ("盘面",ns)] := by
    simp only [col,project,List.filter_cons,List.contains_iff_mem.mpr seat];rfl
  rw [single,List.foldl_append,List.foldl_append,q2.fold,q1.fold] at gain
  rw [single,records_append,records_append,q1.fold] at mem
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · exact no_panel q1 m gift.1.2
    · rw [records,records,List.mem_singleton] at m
      subst b;exact gain gift.2
  exact no_panel q2 m gift.1.2

theorem stays (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (run : execute Round.program s n l = .ok u) (after : Reach Round.program u t)
    (seat : v.seat ∈ who) (mem : r ∈ slice s v.seat ms) (_kind : r.kind = "揭示")
    (gain : (Received u v.seat).count "临时工？" "友" ≠ (Received s v.seat).count "临时工？" "友" + 2)
    (nonFS : q.header.m ≠ "FS") :
    (observed t q v).disclosure m x r a = r.prior := by
  have history := closed init pre seat
  have recent := only_delta h init pre run seat gain
  change r ∈ records (Received s v.seat) (visible s v.seat).length (col v.seat ms) at mem
  obtain ⟨front,z,last,e,at_⟩ := (records_iff _ _ _ _).mp mem
  have visibleEq : visible u v.seat = (visible s v.seat ++ front) ++ z :: last := by
    rw [h.recorded run,visible_record,List.append_assoc,← e];rfl
  have idx : r.index = (visible s v.seat ++ front).length := by rw [at_,List.length_append]
  have win := source nonFS after visibleEq idx
  rw [records_append,List.reverse_append,Nat.zero_add] at win
  have safe : Recent (records (Received s v.seat) (visible s v.seat).length front).reverse := by
    intro y mem
    apply recent y
    change y ∈ records (Received s v.seat) _ (col v.seat ms)
    rw [e,records_append]
    exact List.mem_append_left _ (List.mem_reverse.mp mem)
  rw [Context.disclosure]
  split
  · rename_i active
    have who_ : a = "临时工？" := beq_iff_eq.mp (Bool.and_eq_true_iff.mp active).2
    subst a
    split
    · rename_i last prev more eq
      have plain := safe_append history safe (drop:=[]) (win.symm.trans eq) (by simp)
      rw [if_neg (plain _ _ _ rfl)]
      cases more with
      | nil => rfl
      | cons batch rest =>
        suffices no : ¬(last.kind == "跟随" && selfGift batch prev "临时工？") = true by
          simp only [if_neg no]
        intro hit
        obtain ⟨k,g⟩ := Bool.and_eq_true_iff.mp hit
        exact safe_append history safe (drop:=[last]) (us:=prev::batch::rest)
          (win.symm.trans eq) (by simpa using beq_iff_eq.mp k) _ _ _ rfl g
    · rfl
  · rfl

end Joint.ModuleSupport.Disclosure
