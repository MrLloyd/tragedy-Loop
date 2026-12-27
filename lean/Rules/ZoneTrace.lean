import Rules.ZoneGraph
import Rules.ZoneClear
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

def FitsAt (k : String) (xs w : List V) :=
  (rest k = true → Clear xs ∧ w = []) ∧ (fresh k = true → Dark xs)

def Traced (s : State) :=
  let xs := items s.now "zones"
  let w := items s.now "placedAt"
  Book xs w ∧ ∀ k, s.pc = pcAt k → FitsAt k xs w

theorem read_zone {s xs} (h : Holds (snapshot s) xs) : items s.now "zones" = xs.map Token.value := by
  unfold Holds snapshot at h
  rw [items,h]

theorem read_log {s w} (h : Log s w) : items s.now "placedAt" = w := by rw [items,h]

theorem prove_clear {s xs} (h : Holds (snapshot s) xs) (a : Clear (xs.map Token.value))
    (b : Log s []) : Traced s := by
  simp only [Traced,read_zone h,read_log b]
  exact ⟨blank a,fun _ _ => ⟨fun _ => ⟨a,rfl⟩,fun _ i z f hit => False.elim (a i z f hit)⟩⟩

set_option maxHeartbeats 900000 in
theorem trace_step {c first s u l} (init : Flow.beginGame program extra c = .ok first)
    (prior : Reach program first s) (edge : step program s l = .ok u) (old : Traced s) :
    Traced u := by
  obtain ⟨full,tape⟩ := reachable_layout init prior
  obtain ⟨n,norm,member,exec⟩ := edge_iff.mp edge
  obtain ⟨frame,source,mem,eq,_,_⟩ := normalized_offer norm
  have here : s.pc = pcAt n.node.key := by
    rcases tape_plain Finale.round_flat tape with ⟨k,pc⟩|⟨a,b,finish⟩
    · rw [pc] at source
      have e := congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj source).1)
      exact pc.trans (congrArg pcAt (e.trans eq.symm))
    rw [finish] at source; contradiction
  obtain ⟨xs,hx⟩ := actual_zones zones_layout full
  obtain ⟨ys,hy⟩ := actual_zones zones_layout (step_complete full edge)
  obtain ⟨w,hw⟩ := log_of full
  obtain ⟨m,mode,kit⟩ := reachable_kit init prior
  obtain ⟨_,_,_,phys⟩ := reachable_kit init (Reach.extend prior edge)
  simp only [Traced,read_zone hx,read_log hw] at old kit
  rw [read_zone hy] at phys
  obtain ⟨clear,dark⟩ := old.2 _ here
  have shape := (actual_shape mem).1
  have log := (checks mem).1
  by_cases stable : writer n.node.key = .unchanged
  · simp only [patchShape,witnessKind,stable] at shape log
    have eq : u.now.lookup "zones" = s.now.lookup "zones" :=
      untouched exec (by simpa using shape)
    have stay := Event.Evidence.same_field exec log
    have same : items u.now "zones" = xs.map Token.value := by
      rw [← read_zone hx]; simp only [items,eq]
    have written : Log u w := stay.trans hw
    simp only [Traced,same,read_log written]
    refine ⟨old.1,fun k pc => ?_⟩
    have link := next_link mem exec pc
    simp only [linkAt,stable,Bool.and_eq_true,beq_iff_eq] at link
    exact ⟨fun h => clear (link.1.trans h),fun h => dark (link.2.trans h)⟩
  by_cases change : writer n.node.key = .deal ∨ writer n.node.key = .grant ∨
      writer n.node.key = .reveal ∨ writer n.node.key = .clear
  · obtain ⟨_,openLink,recoverLink,grantLink⟩ := wired_calls installed_verify
    rcases change with kind|kind|kind|kind <;> simp only [patchShape,witnessKind,kind] at shape log
    · obtain ⟨_,stow⟩ := new_deal full mem exec shape mode hx hy kit
      exact prove_clear hy (vacant_is_clear stow) (reset_log full mem exec (.inl kind))
    · have k := writer_grant kind
      obtain ⟨a,rfl⟩ := clear (by rw [k]; rfl)
      obtain ⟨lib,returned⟩ := zone_simple exec shape grantLink hy
      have see : grant program.schema 203 .now "zones" = some (.many .seq entryT) := by decide +kernel
      exact prove_clear hy (a.granted (grant_back (visible_zones hx see) returned))
        ((Event.Evidence.same_field exec log).trans hw)
    · obtain ⟨lib,revealed⟩ := zone_simple exec shape openLink hy
      have see : grant program.schema 21 .now "zones" = some (.many .seq entryT) := by decide +kernel
      have same : Log u w := (Event.Evidence.same_field exec log).trans hw
      simp only [Traced,read_zone hy,read_log same]
      refine ⟨old.1.flip_all (flipped (visible_zones hx see) revealed),fun k pc => ?_⟩
      have link := next_link mem exec pc
      simp [linkAt,kind] at link
      simp [FitsAt,link]
    · obtain ⟨lib,recovered⟩ := zone_simple exec shape recoverLink hy
      have see : grant program.schema 32 .now "zones" = some (.many .seq entryT) := by decide +kernel
      have k := writer_clear kind
      obtain ⟨xs',hx',priorAt⟩ := reachable_locations installed_verify init prior "回收" (by rw [←k]; exact here)
      have same := (V.many.inj (Option.some.inj (hx.symm.trans hx'))).2.2
      have visible : ∀ x ∈ xs.map Token.value, Visible x := by rw [same]; exact priorAt.2
      exact prove_clear hy (clear_after (visible_zones hx see) visible phys recovered)
        (reset_log full mem exec (.inr kind))
  have play := (remaining_play shape stable change).1
  obtain ⟨p,left,right,places,choice,move,log',j⟩ := play_trace full norm member exec play hx hy hw
  have ready : fresh n.node.key = true := by
    simp only [Playing,List.mem_cons,List.not_mem_nil,or_false] at play
    rcases play with h|h|h|h <;> rw [h] <;> rfl
  have host : p = "J" → Clear (xs.map Token.value) :=
    fun h => (clear (by rw [j h]; rfl)).1
  obtain ⟨next,down⟩ := old.1.more kit.2 kit.1.unique (dark ready) host choice move
  simp only [Traced,read_zone hy,read_log log']
  refine ⟨next,fun k pc => ⟨?_,fun _ => down⟩⟩
  have link := next_link mem exec pc
  simp only [Playing,List.mem_cons,List.not_mem_nil,or_false] at play
  rcases play with h|h|h|h <;> rw [h] at link <;>
    change (!rest k && fresh k) = true at link <;> simp at link <;> simp [link]

theorem traced {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : Traced s := by
  induction reach with
  | initial =>
    have empty : Holds (snapshot first) [] :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    have cleared : Log first [] :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    exact prove_clear empty (by simp [Clear]) cleared
  | extend prior edge ih => exact trace_step init prior edge ih

end Rule.Zone
