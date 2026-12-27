import Rules.ZoneDeal
import Rules.ZoneLeader
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

def heldBy (owner : V) : V → Option V
  | .pair (.pair i u) (.pair (.key _ "手中") _) => if i == owner then some u else none
  | _ => none

theorem held_key {o x y} (h : heldBy o x = some y) : key x = .pair o y := by
  unfold heldBy at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i eq
  cases h
  rw [←beq_iff_eq.mp eq]
  rfl

theorem held_distinct {r} (u : uniqueKeys (items r "zones")) (o : V) :
    (Invariant.hand r o).Nodup :=
  filter_keys (f := heldBy o) u (fun _ _ _ _ _ a b => (held_key a).trans (held_key b).symm)

theorem supply {s xs p} (h : Holds (snapshot s) xs) (free : Reserved xs p) :
    (if p = "J" then 3 else 1) ≤ (Invariant.hand s.now (.key "席" p)).length := by
  have lower := distinct_lower (distinct_reusable p (p == "J"))
    (ys := (Invariant.hand s.now (.key "席" p)).map (V.pair (.key "席" p))) (by
    intro i hi
    obtain ⟨k,n,e,_,_⟩ := rows_certified p i hi
    have got := free i hi
    subst i
    refine List.mem_map.mpr ⟨V.pair (.key "牌" k) (.n 1),?_,rfl⟩
    change _ ∈ (items s.now "zones").filterMap (heldBy (.key "席" p))
    rw [read_zone h]
    exact List.mem_filterMap.mpr ⟨V.pair (baseId p k) handValue,got,by
      change (if (V.key "席" p == V.key "席" p) then some _ else none) = _
      rw [beq_self_eq_true,if_pos rfl]⟩)
  by_cases host : p = "J" <;> simpa [reusable,host] using lower

theorem open_for {s xs o} (h : Holds (snapshot s) xs) (good : ∀ x ∈ xs.map Token.value, physical x)
    (z : V) (hit : z ∈ occupied o s.now) :
    ∃ i f, flatCard i z f ∈ xs.map Token.value ∧ team i = (o == .key "席" "J") := by
  change z ∈ (items s.now "zones").filterMap (slot o) at hit
  rw [read_zone h] at hit
  obtain ⟨a,ha,placed⟩ := List.mem_filterMap.mp hit
  obtain ⟨f,eq,side⟩ := slot_is (good _ ha) placed
  exact ⟨_,f,eq ▸ ha,side⟩

theorem hero_ready {s xs p i n} (h : Holds (snapshot s) xs) (old : leads s)
    (u : uniqueKeys (items s.now "zones")) (good : ∀ x ∈ xs.map Token.value, physical x)
    (book : Book (items s.now "zones") (items s.now "placedAt"))
    (dark : Dark (xs.map Token.value)) (pHero : p ≠ "J")
    (own : PointOwner s (.call "G5.轮值" (.n i)) p) (hi : i ∈ [0,1,2])
    (free : Reserved xs p) (few : (uniq (Occupied xs)).length ≤ n) (bound : n ≤ 2) :
    playing s (Invariant.leader s.now i) 1 := by
  rw [player old hi own]
  have size := supply h free
  rw [if_neg pHero] at size
  refine ⟨size,held_distinct u _,?_⟩
  have phys : ∀ x ∈ items s.now "zones", physical x := by rw [read_zone h]; exact good
  have nd := slot_distinct u book phys (.key "席" p)
  have upper := distinct_lower nd (ys := uniq (Occupied xs)) (by
    intro z hz
    obtain ⟨id,f,mem,eq⟩ := open_for h good z hz
    have face := dark _ _ _ mem
    subst f
    exact (mem_uniq ..).mpr (forbidden mem (eq.trans (by simp [pHero]))))
  change _ ≤ 4
  omega

theorem reachable_reserves {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) : Reserves s := by
  obtain ⟨book,shape⟩ := traced init reach
  obtain ⟨u,_⟩ := reachable_ids init reach
  obtain ⟨_,_,_,phys⟩ := reachable_kit init reach
  have here := reachable_locations installed_verify init reach
  constructor
  · intro pc
    obtain ⟨xs,hx,ready⟩ := here _ pc
    have stock := supply hx (ready.1 "J" (by decide))
    have clear := ((shape _ pc).1 rfl).1
    rw [read_zone hx] at phys clear
    have empty : occupied (.key "席" "J") s.now = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨i,f,hit,_⟩ := open_for hx phys z hz
      exact clear _ _ _ hit
    refine ⟨?_,held_distinct u _,?_⟩
    · change 3 ≤ _ at stock
      split <;> omega
    rw [empty]; split <;> decide
  intro i hi pc
  have start : leads s := (reachable_leader init reach).resolve_left (by
    intro eq
    have neq : "首队长" = "放置" ++ toString i :=
      congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj (eq.symm.trans pc)).1)
    have bound : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases bound with rfl|rfl|rfl <;> contradiction)
  have hs : i ∈ [0,1,2] := by simp; omega
  have dark := (shape _ pc).2
  obtain ⟨xs,hx,ready⟩ := here _ pc
  rw [read_zone hx] at phys dark
  have bound : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases bound with rfl|rfl|rfl
  · change ∃ a b c, Turn s a b c ∧ Daily xs [a,b,c] 0 at ready
    obtain ⟨a,b,c,⟨⟨nd,_⟩,own,_⟩,d⟩ := ready
    exact hero_ready hx start u phys book (dark rfl)
      (fun e => (List.nodup_cons.mp nd).1 (by simp [e])) own hs
      (d.free _ (by simp)) d.occupied (by decide)
  · change ∃ a b c, Turn s a b c ∧ Daily xs [b,c] 1 at ready
    obtain ⟨a,b,c,⟨⟨nd,_⟩,_,own,_⟩,d⟩ := ready
    exact hero_ready hx start u phys book (dark rfl)
      (fun e => (List.nodup_cons.mp nd).1 (by simp [e])) own hs
      (d.free _ (by simp)) d.occupied (by decide)
  · change ∃ a b c, Turn s a b c ∧ Daily xs [c] 2 at ready
    obtain ⟨a,b,c,⟨⟨nd,_⟩,_,_,own⟩,d⟩ := ready
    exact hero_ready hx start u phys book (dark rfl)
      (fun e => (List.nodup_cons.mp nd).1 (by simp [e])) own hs
      (d.free _ (by simp)) d.occupied (by decide)

end Rule.Zone
