import Protagonist.History
import Protagonist.Soundness
import Rules.Reachability

/-! 逐停点核验。通用地址的双向等价不要求放置证据、制作族覆盖或文字替换。
完整日志另给出该停点在固定原始根下的唯一标签列。 -/
namespace Joint
open Rule Machine

namespace Forest

theorem collect_mem {t : State} {f : Label → Forest} {xs : List Label} :
    t ∈ (collect f xs).states ↔ ∃ l ∈ xs, t ∈ (f l).states := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect, List.foldr_cons, join, List.mem_append] at *
    simp [ih]

theorem follow_mem {s n visit l t} :
    t ∈ (follow s n visit l).states ↔
      ∃ u, execute Round.program s n l = .ok u ∧ t ∈ (visit u).states := by
  cases he : execute Round.program s n l <;> simp [follow,he]

theorem children_mem {fast h s visit t} :
    t ∈ (children fast h s visit).states ↔
      ∃ n, normalize Round.program s = .ok (some n) ∧
        ∃ l ∈ labels fast h s n, ∃ u, execute Round.program s n l = .ok u ∧
          t ∈ (visit u).states := by
  cases hn : normalize Round.program s with
  | error _ => simp [children,hn]
  | ok opt => cases opt <;> simp [children,hn,collect_mem,follow_mem]

theorem inspect_mem {h s descend t} :
    t ∈ (inspect h s descend).states ↔ fits h s = true ∧
      ((t = s ∧ exactView h s = true) ∨ t ∈ (descend ()).states) := by
  cases hf : fits h s <;> cases he : exactView h s <;> simp [inspect,hf,he]

theorem labels_legal {fast h s n l} (mem : l ∈ labels fast h s n) : l ∈ n.labels := by
  cases fast with
  | false => exact mem
  | true => exact choicesWith_subset ((Space.mem_uniq ..).mp mem)

theorem collect_total {f : Label → Forest} {xs : List Label}
    (ok : ∀ l ∈ xs, (f l).failed = false) :
    (collect f xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := ok x (List.mem_cons_self ..)
    have tl := ih fun l mem => ok l (List.mem_cons_of_mem x mem)
    simpa only [collect,List.foldr_cons,join,hd,Bool.false_or] using tl

theorem inspect_total {h s descend} (ok : (descend () : Forest).failed = false) :
    (inspect h s descend).failed = false := by
  cases hf : fits h s <;> cases he : exactView h s <;> simp [inspect,hf,he,ok]

theorem children_total {c s} {visit : State → Forest} {fast h} (reach : GameReach c s)
    (ok : ∀ t, GameReach c t → (visit t).failed = false) :
    (children fast h s visit).failed = false := by
  cases win : outcome s with
  | some _ =>
    have hn : normalize Round.program s = .ok none := by
      unfold outcome at win
      split at win <;> simp_all [normalize]
    simp [children,hn]
  | none =>
    obtain ⟨xs,en,_,valid⟩ := (reachable_modes c s reach win).1
    obtain ⟨_,_,edge⟩ := reachable_progress c s reach win
    obtain ⟨n,hn,_,_⟩ := edge_iff.mp edge
    have eq : n.labels = xs := by simpa [enabled,hn,Except.map] using en
    simp only [children,hn]
    apply collect_total
    intro l mem
    obtain ⟨t,stepOk⟩ := (valid l).mp (eq ▸ labels_legal mem)
    obtain ⟨m,hm,_,run⟩ := edge_iff.mp stepOk
    rw [hn] at hm
    cases hm
    obtain ⟨root,init,path⟩ := reach
    simpa only [follow,run] using ok t ⟨root,init,.extend path stepOk⟩

end Forest

theorem forest_sound {fast h s d t} (hit : t ∈ (forest fast h s d).states) :
    Witness h s t d := by
  induction d generalizing s with
  | zero =>
    rw [forest, Forest.inspect_mem] at hit
    rcases hit.2 with ⟨rfl,same⟩ | impossible
    · exact ⟨[],Nat.le_refl 0,rfl,same⟩
    · contradiction
  | succ d ih =>
    rw [forest, Forest.inspect_mem] at hit
    rcases hit.2 with ⟨rfl,same⟩ | child
    · exact ⟨[],Nat.zero_le _,rfl,same⟩
    obtain ⟨n,hn,l,mem,u,run,sub⟩ := Forest.children_mem.mp child
    have e := edge_iff.mpr ⟨n,hn,Forest.labels_legal mem,run⟩
    obtain ⟨ls,len,rest,same⟩ := ih sub
    exact ⟨l::ls,Nat.succ_le_succ len,by simp [replay,e,Except.bind,rest],same⟩

private theorem forest_complete_aux {fast : Bool} {h root s d t}
    (law : fast = true → PlacementLaw h root)
    (reach : Reach Round.program root s) (w : Witness h s t d) :
    t ∈ (forest fast h s d).states := by
  obtain ⟨ls,len,replayed,same⟩ := w
  induction ls generalizing s d with
  | nil =>
    have fit := fits_of_replay replayed same
    cases replayed
    cases d <;> rw [forest, Forest.inspect_mem] <;> exact ⟨fit,.inl ⟨rfl,same⟩⟩
  | cons l ls ih =>
    have fit := fits_of_replay replayed same
    cases d with
    | zero => simp at len
    | succ d =>
      rw [forest, Forest.inspect_mem]
      refine ⟨fit,.inr (Forest.children_mem.mpr ?_)⟩
      cases stepOk : step Round.program s l with
      | error _ => simp [replay,stepOk,Except.bind] at replayed
      | ok u =>
        simp only [replay,stepOk,Except.bind] at replayed
        obtain ⟨n,hn,legal,run⟩ := edge_iff.mp stepOk
        refine ⟨n,hn,l,?_,u,run,ih (.extend reach stepOk) (by simpa using len) replayed⟩
        cases fast with
        | false => exact legal
        | true => exact (Space.mem_uniq ..).mpr (choicesWith_complete legal
            (law rfl reach hn stepOk replayed same))

theorem forest_complete {h s d t} (w : Witness h s t d) :
    t ∈ (forest false h s d).states :=
  forest_complete_aux (fun bad => by contradiction) .initial w

theorem forest_fast_complete {h root s d t}
    (law : PlacementLaw h root) (reach : Reach Round.program root s) (w : Witness h s t d) :
    t ∈ (forest true h s d).states :=
  forest_complete_aux (fun _ => law) reach w

theorem forest_total {c s} (reach : GameReach c s) (fast : Bool) (h : Target) (d : Nat) :
    (forest fast h s d).failed = false := by
  induction d generalizing s with
  | zero => rw [forest]; exact Forest.inspect_total rfl
  | succ d ih =>
    rw [forest]
    apply Forest.inspect_total
    exact Forest.children_total reach (fun _ r => ih r)

theorem forest_labels {s t ls} (r : replay Round.program s ls = .ok t) :
    (t.log.drop s.log.length).map Event.label = ls := by
  suffices all : t.log.map Event.label = s.log.map Event.label ++ ls by
    have len : s.log.length = (s.log.map Event.label).length := (List.length_map _).symm
    rw [List.map_drop,all,len,List.drop_left]
  induction ls generalizing s with
  | nil => cases r; simp
  | cons l ls ih =>
    cases e : step Round.program s l with
    | error _ => simp [replay,e,Except.bind] at r
    | ok u =>
      obtain ⟨_,log,_⟩ := Space.Safety.exact_event e
      simp only [replay,e,Except.bind] at r
      simp [ih r,log]

end Joint
