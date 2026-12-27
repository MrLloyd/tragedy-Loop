import Rules.EventRosterName

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def validStart : V → Bool
  | .key sort k => sort == "区域" && ("远方" :: boardNames).contains k
  | _ => false
theorem valid_start {z} (h : validStart z = true) : ∃ k ∈ "远方" :: boardNames, z = V.key "区域" k := by
  cases z <;> try contradiction
  rename_i sort k
  simp only [validStart,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  exact ⟨k,h.2,by rw [h.1]⟩

def validCard : V → Bool
  | .pair (.key _ c) (.pair (.many _ _ xs) _) =>
    characterNames.contains c && xs.all validStart
  | _ => false

theorem card_starts : (Progress.items Constants.characters).all validCard = true := by decide +kernel

def cardCheck :=
  let a := v "初区卡"
  let row := v "角色行"
  let loc := castOrigin a
  let validOrigin := E.cond (a.first.eq (card "手下")) (no (present loc))
    ((charStarts row).has (get loc (.key "区域" "")))
  anyOf "角色行" (.lit Constants.characters) (both (row.first.eq a.first) validOrigin)

def listedCard (a : V) := ∃ c ∈ characterNames, a = V.key "卡" c
def startOK (a z : V) :=
  (a = V.key "卡" "手下" ∧ z = V.null areaT) ∨
  (a ≠ V.key "卡" "手下" ∧ ∃ k ∈ "远方" :: boardNames, z = V.just (.key "区域" k))

theorem one_start {a role z tail s env lib}
    (well : Typed a cardT) (data : Typed z (.opt areaT))
    (check : eval lib s (("初区卡",.pair a (.pair role (.pair z tail)))::env) cardCheck =
      .ok (.b true)) : listedCard a ∧ startOK a z := by
  obtain ⟨name,rfl⟩ := typed_key well
  obtain ⟨_,_,item,_,read,member,seen⟩ := any_witness check
  rw [eval.eq_1] at read
  cases read
  have valid := List.all_eq_true.mp card_starts _ member
  obtain ⟨id,place⟩ := checked_both seen
  clear member
  unfold validCard at valid
  split at valid <;> try contradiction
  rename_i sort c kind ty xs rest
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at valid
  simp [v,E.first,E.eq,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
    Unary.apply,Binary.apply,Bind.bind,Except.bind] at id
  obtain ⟨rfl,sameKey⟩ := id
  subst c
  refine ⟨⟨_,valid.1,rfl⟩,?_⟩
  simp [castOrigin,v,charStarts,card,E.key,E.first,E.second,E.eq,eval.eq_6,eval.eq_5,eval.eq_4,
    eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply,
    Binary.apply,Pure.pure,Except.pure] at place
  by_cases same : name = "手下"
  · left
    subst name
    refine ⟨rfl,?_⟩
    rcases typed_opt data with yes|⟨u,rfl,_⟩
    · exact yes
    · simp [no,present,E.first,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,
        Unary.apply,Bind.bind,Except.bind] at place
  right
  refine ⟨by simp [same],?_⟩
  rcases typed_opt data with rfl|⟨u,rfl,_⟩
  · simp [same,E.has,Casting.get,E.key,E.first,E.second,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
      List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at place
    have bad := valid.2 _ place
    simp [validStart,boardNames] at bad
  · simp [same,E.has,Casting.get,E.key,E.first,E.second,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
      List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at place
    obtain ⟨k,mem,rfl⟩ := valid_start (valid.2 _ place)
    exact ⟨k,mem,rfl⟩

theorem object_rows {r xs}
    (valid : Valid r) (read : (validView r).now.lookup "roster" = some (.many .seq castT xs))
    (well : Elements xs castT) :
    (xs.map Invariant.key).Nodup ∧ V.key "卡" "临时工？" ∉ xs.map Invariant.key ∧
      ∀ a role z tail, V.pair a (.pair role (.pair z tail)) ∈ xs → listedCard a ∧ startOK a z := by
  have check := checked_cast valid
  rw [castOK,eval.eq_7] at check
  obtain ⟨slot,_,proof⟩ := ok_bind check
  have namesOK := checked_each proof _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  have hidden := checked_each proof _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  have starts := checked_each proof _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  refine ⟨distinct_seq (names_exact cast_names _ read well) namesOK,
    excludes_variant (names_exact cast_names _ read well) hidden,?_⟩
  obtain ⟨_,_,rows,each⟩ := all_witness starts
  rw [roster,field_now read] at rows
  cases rows
  intro a role z tail m
  have t := well _ m
  exact one_start (left t) (left (right (right t))) (each _ m)

theorem reachable_roster {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Crew s.now := by
  obtain ⟨r,xs,valid,r0,here,well⟩ := read_roster init reachable
  obtain ⟨ok,none,begins⟩ := object_rows valid r0 well
  have rows : Invariant.items s.now "roster" = xs := by rw [Invariant.items,here]
  have names : Invariant.names s.now = xs.map Invariant.key := by rw [Invariant.names,rows]
  refine ⟨by rwa [names],by rwa [names],?_,?_⟩
  · intro a h
    have fromRoster (mem : a ∈ Invariant.names s.now) : listedCard a := by
      rw [names] at mem
      obtain ⟨x,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,b,rfl,_,tb⟩ := typed_pair (well _ member)
      obtain ⟨role,c,rfl,_,tc⟩ := typed_pair tb
      obtain ⟨z,tail,rfl,_,_⟩ := typed_pair tc
      exact (begins _ _ _ _ member).1
    rw [Invariant.entities] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|mem
      · exact ⟨"临时工？",by decide,rfl⟩
      · exact fromRoster mem
    · exact fromRoster h
  · intro a role z tail m
    rw [rows] at m
    exact (begins _ _ _ _ m).2

end Rule.Ledger
