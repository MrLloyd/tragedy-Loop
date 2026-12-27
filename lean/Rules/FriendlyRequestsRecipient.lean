import Rules.FriendlyRequestsGroups

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def From (es : List V) (lib : Library) (s : Snapshot) (env : Row) (e : E) :=
  ∀ out x, eval lib s env e = .ok out → Has x out → x ∈ es

theorem From.kept {es lib s env e} (h : From es lib s env e) (i t cond) :
    From es lib s env (keep i e t cond) := by
  intro out x ev m
  obtain ⟨_,_,_,src,rfl,sub⟩ := keep_sublist ev
  obtain ⟨_,_,_,eq,seen⟩ := m
  cases eq
  exact h _ _ src ⟨_,_,_,rfl,sub.subset seen⟩

theorem first_arg {lib s env e out ps}
    (scope : Scope s.now) (src : From (Invariant.entities s.now) lib s env e)
    (run : eval lib s env (singletonArgs e) = .ok out) (seen : Has ps out) :
    First (Invariant.entities s.now) ps := by
  rw [singletonArgs,collect] at run
  obtain ⟨x,_,_,_,rows,m,item,h⟩ := unpack run seen
  have mem := src _ _ rows m
  obtain ⟨a,_,rfl⟩ := scope.crew.listed _ mem
  have tag := Agree.one_run item h
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5] at tag
  exact ⟨a,[],mem,(Except.ok.inj tag).symm⟩

theorem second_arg {lib s env e names out ps}
    (scope : Scope s.now) (src : From (Invariant.entities s.now) lib s env e)
    (run : eval lib s env (pairedArgs e (klist "文本" names)) = .ok out) (seen : Has ps out) :
    ∃ a k, CardAt (Invariant.entities s.now) a ∧ k ∈ names ∧ ps = data [a,k] := by
  rw [pairedArgs] at run
  obtain ⟨x,_,_,_,rows,m,item,h⟩ := unpack run seen
  have mem := src _ _ rows m
  obtain ⟨a,_,rfl⟩ := scope.crew.listed _ mem
  rw [collect] at item
  obtain ⟨kind,_,_,_,list,present,term,hit⟩ := unpack item h
  rw [klist,eval.eq_1] at list
  cases list
  obtain ⟨_,_,_,eq,inside⟩ := present
  cases eq
  obtain ⟨k,listed,rfl⟩ := List.mem_map.mp inside
  have tag := Agree.one_run term hit
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5] at tag
  exact ⟨a,k,mem,listed,(Except.ok.inj tag).symm⟩

theorem first_paired {lib s env e out ps}
    (scope : Scope s.now) (src : From (Invariant.entities s.now) lib s env e)
    (run : eval lib s env (pairedArgs e modes) = .ok out) (seen : Has ps out) :
    First (Invariant.entities s.now) ps := by
  obtain ⟨a,k,m,_,rfl⟩ := second_arg scope src run seen
  exact ⟨a,[word k],m,rfl⟩

theorem ordinary_arg {s env e out ps}
    (scope : Scope s.now)
    (own : From (Invariant.entities s.now) paramsLib s env neighbors)
    (other : From (Invariant.entities s.now) paramsLib s env others)
    (allowed : e ∈ primary)
    (run : eval paramsLib s env e = .ok out) (seen : Has ps out) :
    First (Invariant.entities s.now) ps := by
  have alive : From (Invariant.entities s.now) paramsLib s env live :=
    fun _ _ ev h => in_play ⟨_,_,rfl,rfl,rfl⟩ scope ev h
  have global : From (Invariant.entities s.now) paramsLib s env exceptActor := alive.kept _ _ _
  simp only [primary,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first_arg scope other run seen
  · exact first_arg scope global run seen
  · exact first_arg scope own run seen
  · exact first_arg scope (global.kept _ _ _) run seen
  · exact first_arg scope own (yes_branch run seen).2 seen
  · exact first_paired scope other run seen
  · exact first_paired scope (own.kept _ _ _) run seen

theorem media_arg {s env out ps}
    (scope : Scope s.now)
    (own : From (Invariant.entities s.now) paramsLib s env neighbors)
    (run : eval paramsLib s env media = .ok out) (seen : Has ps out) :
    News (Invariant.entities s.now) ps := by
  rw [media,singletonArgs,collect] at run
  obtain ⟨x,_,_,_,rows,m,item,h⟩ := unpack run seen
  have originName : ∃ a, x = word a ∧ (CardAt (Invariant.entities s.now) a ∨ a ∈ boardNames) := by
    rcases Agree.from_cat rows m with ⟨_,real,hit⟩|⟨_,board,hit⟩
    · rw [Finale.texts,collect] at real
      obtain ⟨q,_,_,_,source,known,tag,inside⟩ := unpack real hit
      have entity := own _ _ source known
      obtain ⟨a,_,rfl⟩ := scope.crew.listed _ entity
      have mark := Agree.one_run tag inside
      rw [text,eval.eq_4,v,eval.eq_2] at mark
      exact ⟨a,(Except.ok.inj mark).symm,.inl entity⟩
    · obtain ⟨yes,args⟩ := yes_branch board hit
      obtain ⟨_,_,_,value,_⟩ := Event.Bound.bin_result yes
      obtain ⟨_,boardsRead,membership⟩ := Progress.member_trace value yes
      rw [boards,eval.eq_1] at boardsRead
      cases boardsRead
      obtain ⟨_,_,_,eq,listed⟩ := membership.mpr rfl
      cases eq
      change _ ∈ boardNames.map (V.key "区域") at listed
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp listed
      simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,E.empty,
        eval.eq_1,eval.eq_4,eval.eq_5,value] at args
      cases args
      obtain ⟨_,_,_,same,present⟩ := hit
      cases same
      exact ⟨a,List.mem_singleton.mp present,.inr mem⟩
  obtain ⟨a,rfl,whereTo⟩ := originName
  have tag := Agree.one_run item h
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5] at tag
  exact ⟨a,whereTo,(Except.ok.inj tag).symm⟩

end Rule.Ledger.Friend
