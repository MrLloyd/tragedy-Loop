import Inverse.Opening

/-! 从首盘反解的各个局部选项。最终仍要经过 F2 联立检查和正式重放。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine

private theorem unique_length (xs acc : List String) :
    (List.eraseDups.loop xs acc).length ≤ xs.length + acc.length ∧
    ((List.eraseDups.loop xs acc).length = xs.length + acc.length →
      xs.Nodup ∧ ∀ x ∈ xs, x ∉ acc) := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    rw [List.eraseDups.loop,List.elem_eq_mem,List.length_cons]
    by_cases h : x ∈ acc
    · simp only [decide_eq_true h]
      have := (ih acc).1
      exact ⟨by omega,fun e => by omega⟩
    · simp only [decide_eq_false h]
      obtain ⟨le,back⟩ := ih (x :: acc)
      rw [List.length_cons] at le back
      refine ⟨by omega,fun e => ?_⟩
      obtain ⟨nd,apart⟩ := back (by omega)
      refine ⟨List.nodup_cons.mpr ⟨fun hx => apart x hx List.mem_cons_self,nd⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact fun mem => apart y hy (List.mem_cons_of_mem _ mem)

private theorem append_one {xs : List String} {x : String}
    (nd : xs.Nodup) (fresh : x ∉ xs) : (xs ++ [x]).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨nd,by simp,?_⟩
  intro y hy z hz
  obtain rfl := List.mem_singleton.mp hz
  exact fun he => fresh (he ▸ hy)

def rosterFor (b : Board) (late student : Bool) : Roster :=
  let places := b.places ++ (if late then [("神灵","神社")] else []) ++
    (if student then [("转校生","学校")] else [])
  let names := places.map Prod.fst
  ⟨places,b.calendar.map (options b.m names),if late then b.loops-1 else 1,
    if student then b.days else 1,if names.contains "大人物" then boards.length else 1⟩

theorem rosters_iff {b : Board} {r : Roster} (valid : ValidBoard b) :
    r ∈ rosters b ↔ ∃ late student,
      (late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops) ∧
      rosterFor b late student = r := by
  have pos := valid.2.2.1
  let gs := if (b.places.lookup "神灵").isSome || b.loops == 1 then [false] else [false,true]
  have cond (g : Bool) : g ∈ gs ↔ (g = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops) := by
    cases g <;> cases el : b.places.lookup "神灵" <;> by_cases e : b.loops = 1 <;>
      simp [gs,el,e] <;> omega
  change r ∈ gs.flatMap (fun g => [false,true].map (rosterFor b g)) ↔ _
  simp only [List.mem_flatMap,cond,List.mem_map]
  constructor
  · rintro ⟨g,h,t,_,eq⟩
    exact ⟨g,t,h,eq⟩
  · rintro ⟨g,t,h,eq⟩
    exact ⟨g,h,t,by cases t <;> simp,eq⟩

theorem roster_nodup {a h b r} (hb : board a h = .ok b) (hr : r ∈ rosters b) :
    (r.places.map Prod.fst).Nodup := by
  have valid := board_valid hb
  have nd := ((unique_length (b.places.map Prod.fst) []).2 valid.1).1
  have fresh := valid.2.1
  obtain ⟨g,t,legal,rfl⟩ := (rosters_iff valid).mp hr
  cases g with
  | false =>
    cases t <;> simp [rosterFor,nd,append_one nd fresh]
  | true =>
    have missing : "神灵" ∉ b.places.map Prod.fst := by
      intro mem
      obtain ⟨p,hp,he⟩ := List.mem_map.mp mem
      have hne := List.lookup_eq_none_iff.mp (legal rfl).1 p hp
      simp [he] at hne
    have nd' := append_one nd missing
    have more : "转校生" ∉ b.places.map Prod.fst ++ ["神灵"] := by simp [fresh]
    cases t <;> simp only [rosterFor,if_true, Bool.false_eq_true,if_false,
      List.append_nil,List.map_append,List.map_cons,List.map_nil]
    · exact nd'
    · exact append_one nd' more

/-- 0 编码未采用。对首盘可见神灵只允许第 1 轮，转校生第 1 天仍未复原。 -/
def Schedule (b : Board) (g j : Nat) : Prop :=
  g ≤ b.loops ∧ j ≤ b.days ∧ ((b.places.lookup "神灵").isSome = true ↔ g = 1)

theorem schedule_iff {b : Board} (valid : ValidBoard b) (g j : Nat) :
    Schedule b g j ↔
    ∃ late student, (late = true → b.places.lookup "神灵" = none ∧ 2 ≤ b.loops) ∧
      ∃ l < (rosterFor b late student).loops, ∃ d < (rosterFor b late student).days,
        g = (if (b.places.lookup "神灵").isSome then 1 else if late then 2+l else 0) ∧
        j = (if student then 1+d else 0) := by
  have pos := valid.2.2.1
  constructor
  · rintro ⟨hg,hj,seen⟩
    refine ⟨decide (2 ≤ g),decide (1 ≤ j),?_,g-2,?_,j-1,?_,?_,?_⟩
    · simp only [decide_eq_true_eq]
      intro h
      cases hs : b.places.lookup "神灵" with
      | none => exact ⟨rfl,by omega⟩
      | some => simp [hs] at seen; omega
    · simp only [rosterFor,decide_eq_true_eq]; split <;> omega
    · simp only [rosterFor,decide_eq_true_eq]; split <;> omega
    · simp only [seen,decide_eq_true_eq]; split <;> first | omega | split <;> omega
    · simp only [decide_eq_true_eq]; split <;> omega
  · rintro ⟨late,student,guard,l,hl,d,hd,rfl,rfl⟩
    cases hs : b.places.lookup "神灵" <;> cases late <;> cases student <;>
      simp [Schedule,rosterFor,hs] at guard hl hd ⊢ <;> omega

def EventOption (m : String) (names : List String) (d : Day) (v : V) (c : Json) : Prop :=
  match v with
  | .pair (.key _ scope) (.pair (.key _ eid) (.key _ label)) =>
    scope = m ∧ (label = d.2.1 ∨ eid = "MZ.E3") ∧
    ∃ who ∈ (if eid ∈ ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"] then boards else names),
      Json.mkObj [("day",toJson d.1),("title",toJson d.2.1),("note",toJson d.2.2),
        ("event",toJson eid),("actor",toJson who),("secret",.str "")] = c
  | _ => False

theorem options_iff {m names d c} :
    c ∈ options m names d ↔ ∃ v ∈ incidentRows, EventOption m names d v c := by
  rw [options,List.mem_flatMap]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  unfold dayOptions EventOption
  split
  · rename_i _ scope _ eid _ label _
    by_cases hs : scope = m <;> by_cases hl : label = d.2.1 <;>
      by_cases he : eid = "MZ.E3" <;> simp [hs,hl,he,List.mem_map]
  · simp

def pathFor (leader : String) (d : Option Nat) (places : Positions)
    (draw : List Label) : List Label :=
  let people := ["0","1","2"]
  let auto : Label := ⟨.auto,[]⟩
  let area : List Label := (places.lookup "手下").toList.map fun z =>
    ⟨.pick ["J"],[.key "区域" z]⟩
  [⟨.pick people,[.key "席" leader]⟩,auto] ++ area ++ draw ++
    [if d == some 1 then ⟨.pick people,[.b false]⟩ else auto,auto]

/-- 一个抽取对全部授权席同时作证，不能逐席各取一个抽取。 -/
theorem openingPaths_iff {a m leader d places msgs labels} :
    labels ∈ openingPaths a m leader d places msgs ↔
    (m ≠ "LL" ∧ pathFor leader d places [] = labels) ∨
    (m = "LL" ∧ ∃ pair ∈ Finale.orders,
      (∀ p ∈ a.seats.zip msgs, ∃ x, (["0","1","2"].zip pair.2).lookup p.1 = some x ∧
        ("字母",[x]) ∈ p.2) ∧
      pathFor leader d places [⟨.draw,[.key "文本" pair.1]⟩] = labels) := by
  by_cases hm : m = "LL"
  · simp only [openingPaths,hm,bne_self_eq_false,Bool.false_eq_true,if_false,
      List.mem_map,List.mem_filterMap,ne_eq,not_true_eq_false,false_and,false_or,true_and]
    constructor
    · rintro ⟨draw,⟨pair,hp,eq⟩,hd⟩
      split at eq
      · rename_i ok
        cases eq
        refine ⟨pair,hp,?_,hd⟩
        intro p hm'
        have hx := List.all_eq_true.mp ok p hm'
        cases he : (["0","1","2"].zip pair.2).lookup p.1 <;>
          simp [he] at hx ⊢
        exact hx
      · contradiction
    · rintro ⟨pair,hp,ok,hd⟩
      refine ⟨_,⟨pair,hp,?_⟩,hd⟩
      rw [if_pos]
      apply List.all_eq_true.mpr
      intro p hp'
      obtain ⟨x,hx,hm'⟩ := ok p hp'
      simp [hx,hm']
  · simp only [openingPaths,if_pos (bne_iff_ne.mpr hm),List.map_cons,List.map_nil,
      List.mem_singleton,hm,true_and,false_and,or_false]
    rw [and_iff_right hm]
    exact eq_comm

end Inverse.Opening
