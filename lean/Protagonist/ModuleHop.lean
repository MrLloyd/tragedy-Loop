import Protagonist.ModuleReadChain

/-! 一条可达整边在每个授权列中至多有一次盘差。若有换相，
    换相行就是整步的前后盘，左右不再存在另一条盘差。 -/
namespace Joint.ModuleSupport.Delta
open Rule Machine Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def isPanel (u : Read) := u.kind == "盘面"
def Silent (xs : List Read) := ∀ r ∈ xs, r.kind ≠ "盘面"

variable {j : Lean.Json} {a : String} {root s t : State} {p q : Panel}
  {xs ys : List Read} {r : Read}

theorem no_panels {ms i} (h : QuietMsgs ms) :
    (records p i ms).filter isPanel = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u m eq
  exact no_panel h m (beq_iff_eq.mp eq)

theorem Hop.outside (hop : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (off : a ∉ who) : Silent xs := by
  obtain ⟨n,l,ms,norm,legal,ran,sent,rfl⟩ := hop.ran
  have next := Reach.extend reach (edge_iff.mpr ⟨_,norm,legal,ran⟩)
  obtain ⟨_,ok,eq⟩ := record_delta ran a
  cases Except.ok.inj (ok.symm.trans sent)
  intro r mem
  exact no_panel (outside_seat init next off) (by rw [eq];exact List.mem_append_right _ mem)

theorem Hop.one (hop : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root) :
    (xs.filter isPanel).length ≤ 1 := by
  by_cases seat : a ∈ who
  · obtain ⟨n,l,ms,norm,legal,ran,sent,rfl⟩ := hop.ran
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init reach norm legal sent
    obtain ⟨x,y,k,pre,tail,first,last,keys,q1,q2,eq⟩ := displayed h init reach a
    have cx := safe reach norm legal h _ _ (by decide) first
    have cy := safe reach norm legal h _ _ (by decide) last
    change ((records (Received s a) (visible s a).length (col a ms)).filter isPanel).length ≤ 1
    rw [eq]
    rcases report_shape seat (plain_intact keys cx cy) with ⟨nil,_⟩|⟨args,one,_⟩
    · rw [nil,List.append_nil,records_append,List.filter_append,no_panels q1,no_panels q2]
      decide
    · rw [one,List.append_assoc,List.singleton_append,records_append,List.filter_append,
        no_panels q1,records,List.filter_cons,no_panels q2]
      split <;> simp
  · have nil : xs.filter isPanel = [] := List.filter_eq_nil_iff.mpr
      (fun r m h => hop.outside init reach seat r m (beq_iff_eq.mp h))
    rw [nil];decide

theorem Hop.read (hop : Hop a s t xs) (mem : r ∈ xs) : r.post = r.prior.step r.msg := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := hop.ran
  obtain ⟨_,_,_,_,rfl⟩ := (records_iff _ _ _ _).mp mem
  rfl

theorem Hop.changed (hop : Hop a s t xs) (mem : r ∈ xs) (h : r.changed = true) :
    r.kind = "盘面" := by
  by_cases equal : r.kind = "盘面"
  · exact equal
  have ne : r.msg.1 ≠ "盘面" := equal
  rw [Read.changed,hop.read mem,Panel.step,if_neg (by simpa using ne)] at h
  simp at h

theorem Hop.panel (hop : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root)
    (mem : r ∈ xs) (kind : r.kind = "盘面") : a ∈ who ∧ SeenPanel s t a r := by
  have seat : a ∈ who := by
    by_cases valid : a ∈ who
    · exact valid
    exact False.elim (hop.outside init reach valid r mem kind)
  obtain ⟨n,l,ms,norm,legal,ran,sent,rfl⟩ := hop.ran
  exact ⟨seat,seen_panel init reach norm legal ran sent seat safe mem kind⟩

theorem Hop.around (hop : Hop a s t (xs ++ r :: ys))
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root)
    (kind : r.kind = "盘面") : Silent xs ∧ Silent ys := by
  have single := hop.one init reach safe
  rw [List.filter_append,List.filter_cons,if_pos (show isPanel r = true by simp [isPanel,kind]),
    List.length_append,List.length_cons] at single
  have l : (xs.filter isPanel).length = 0 := by omega
  have r : (ys.filter isPanel).length = 0 := by omega
  simpa only [Silent,List.length_eq_zero_iff,List.filter_eq_nil_iff,isPanel,beq_iff_eq]
    using And.intro l r

theorem Hop.unchanged (hop : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root)
    (same : (Received t a).phase = (Received s a).phase) : Unchanged xs := by
  intro r m change
  have h := (hop.panel init reach safe m (hop.changed m change)).2
  simp [Read.changed,h.before,h.after,same] at change

end Joint.ModuleSupport.Delta
