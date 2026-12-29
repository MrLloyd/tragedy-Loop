import Protagonist.Protocol
import Protagonist.HistoryProof
import Protagonist.Soundness
import Rules.Reachability
import Rules.Installed

/-! 基准直接量化 Json.parse、正式初始化和原始可达，而非某个有限测试空间。 -/
namespace Joint
open Lean Rule Machine

def Start (q : Query) (j : Json) (s : State) : Prop :=
  Flow.beginGame Round.program Round.extra j = .ok s ∧ q.agrees j s = true

def Original (q : Query) (k : String) : Prop :=
  ∃ w j s t, Json.parse w = .ok j ∧ Start q j s ∧ Reach Round.program s t ∧
    exactView q.target t = true ∧ gameKey j = k

theorem start_iff {j q s} : begin? q j = .ok (some s) ↔ Start q j s := by
  have init : ∀ t, Flow.beginGame Round.program Round.extra j = .ok t →
      (Casting.parse j).isOk = true := by
    intro t h
    unfold Flow.beginGame at h
    cases eq : Casting.parse j with
    | error _ => simp [eq,Bind.bind,Except.bind] at h
    | ok _ => rfl
  cases e : Flow.beginGame Round.program Round.extra j with
  | error why =>
    cases hp : (Casting.parse j).isOk <;>
      simp [Start,begin?,hp,e,Bind.bind,Except.bind,Pure.pure,Except.pure]
  | ok t =>
    cases agree : q.agrees j t <;>
      simp [Start,begin?,init t e,e,agree,Bind.bind,Except.bind,Pure.pure,Except.pure]
    all_goals first | (rintro ⟨rfl,h⟩; contradiction) | (intro he; cases he; assumption)

theorem firstHit_total {xs : List α} {f : α → Report}
    (ok : ∀ x ∈ xs, (f x).failed = false) : (firstHit f xs).failed = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [firstHit]
    have h := ok a (by simp)
    have k := ih fun x hx => ok x (by simp [hx])
    split <;> simp [h,k]

theorem total {c s} (reach : GameReach c s) (opts h d) : (search opts h s d).failed = false := by
  induction d generalizing s with
  | zero => rw [search]; split <;> try rfl
            split <;> rfl
  | succ d ih =>
    rw [search]
    split
    · rfl
    split
    · rfl
    cases win : outcome s with
    | some winners =>
      have hn : normalize Round.program s = .ok none := by
        unfold outcome at win
        split at win <;> simp_all [normalize]
      rw [hn]
    | none =>
      obtain ⟨labels,en,_,exactLabels⟩ := (reachable_modes c s reach win).1
      obtain ⟨l,t,stepOk⟩ := reachable_progress c s reach win
      obtain ⟨n,hn,_,_⟩ := edge_iff.mp stepOk
      have eq : labels = n.labels := by
        simp [enabled,hn,Except.map] at en
        exact en.symm
      rw [hn]
      apply firstHit_total
      intro x hx
      have hl := choicesWith_subset ((Space.mem_uniq ..).mp hx)
      obtain ⟨u,eu⟩ := (exactLabels x).mp (eq.symm ▸ hl)
      obtain ⟨m,hm,_,run⟩ := edge_iff.mp eu
      rw [hn] at hm
      cases hm
      obtain ⟨root,init,path⟩ := reach
      simp only [edge,run,explored]
      exact ih ⟨root,init,.extend path eu⟩

theorem begin_total (q : Query) (c : Json) : ∃ o, begin? q c = .ok o := by
  cases e : Casting.parse c with
  | error _ => exact ⟨none, by simp [begin?,e]; rfl⟩
  | ok r =>
    obtain ⟨s,init,_⟩ := Installed.initial e
    cases h : q.agrees c s <;>
      simp [begin?,e,init,h,Bind.bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]


def Anchored (q : Query) (x : Hit) : Prop :=
  Json.parse x.writing = .ok x.candidate ∧
  ∃ s, Start q x.candidate s ∧ Reach Round.program s x.state

def ValidHit (q : Query) (x : Hit) : Prop :=
  Json.parse x.writing = .ok x.candidate ∧
  ∃ s, Start q x.candidate s ∧ Reach Round.program s x.state ∧ exactView q.target x.state = true

theorem ValidHit.anchor {q x} (h : ValidHit q x) : Anchored q x := by
  obtain ⟨w,s,b,p,_⟩ := h
  exact ⟨w,s,b,p⟩

theorem transfer {q old : Query} {h : Hit} (ext : q.extendsOld old = true)
    (valid : Anchored old h) : Anchored q h := by
  simp only [Query.extendsOld,Bool.and_eq_true, decide_eq_true_eq] at ext
  obtain ⟨⟨⟨⟨_,hdr⟩,_⟩,seats⟩,_⟩ := ext
  obtain ⟨enc,s,⟨start,agrees⟩,w⟩ := valid
  exact ⟨enc,s,⟨start,by simpa only [Query.agrees,hdr,seats] using agrees⟩,w⟩

theorem checked_ok {q : Query} {w j root s} (parsed : Json.parse w = .ok j)
    (init : Start q j root) (path : Reach Round.program root s) (fast d) :
    ∃ xs, checked w j (forest fast q.target s d) = .ok xs ∧ ∀ x ∈ xs, ValidHit q x := by
  have noerr := forest_total (c:=j) (s:=s) ⟨root,init.1,path⟩ fast q.target d
  refine ⟨_, by simp only [checked,noerr,Bool.false_eq_true,if_false]; rfl, ?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ls,_,endp,view⟩ := forest_sound ht
  obtain ⟨before,rb⟩ := reach_replay path
  exact ⟨parsed,root,init,replay_reach (xs:=before ++ ls)
    (by simp [replay_add,rb,Except.bind,endp]),view⟩

def Productive (q : Query) (r : Except String (List Hit)) : Prop :=
  ∃ xs, r = .ok xs ∧ ∀ x ∈ xs, ValidHit q x

theorem empty_ok (q : Query) : Productive q (.ok []) := ⟨[],rfl,by simp⟩

theorem examine_ok (fast q w d) : Productive q (examine fast q w d) := by
  unfold examine
  cases hj : Json.parse w with
  | error => exact empty_ok _
  | ok j =>
    obtain ⟨o,ho⟩ := begin_total q j
    cases o with
    | none => simp only [ho]; exact empty_ok _
    | some s => simp only [ho]; exact checked_ok hj (start_iff.mp ho) .initial _ _

theorem suggest_ok (q w) : Productive q (suggest q w) := by
  unfold suggest
  cases hj : Json.parse w with
  | error => exact empty_ok _
  | ok j =>
    obtain ⟨o,ho⟩ := begin_total q j
    cases o with
    | none => simp only [ho]; exact empty_ok _
    | some s =>
      have init := start_iff.mp ho
      have noerr := total (c:=j) (s:=s) ⟨s,init.1,.initial⟩ {} q.target (q.budget 0)
      simp only [ho,noerr,Bool.false_eq_true,if_false]
      refine ⟨_,rfl,?_⟩
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨ls,_,r,v⟩ := search_sound (Option.mem_def.mp (Option.mem_toList.mp hu))
      exact ⟨hj,s,init,replay_reach r,v⟩

theorem batch_ok (s : Session) (old : ∀ x ∈ s.prior, Anchored s.plan.q x) :
    ∃ xs, s.batch = .ok xs ∧ ∀ x ∈ xs, ValidHit s.plan.q x := by
  change Productive s.plan.q s.batch
  unfold Session.batch
  cases hp : s.prior with
  | cons x xs =>
    obtain ⟨parsed,root,init,path⟩ := old x (by simp [hp])
    exact checked_ok parsed init path _ _
  | nil =>
    simp only [Session.page]
    split
    · exact examine_ok ..
    · split <;> split
      · exact empty_ok _
      · exact suggest_ok ..
      · exact empty_ok _
      · exact examine_ok ..

theorem universal_iff (q : Query) (x : Hit) :
    (∃ i xs, universal q (diagonal i) = .ok xs ∧ x ∈ xs) ↔ ValidHit q x := by
  constructor
  · rintro ⟨i,xs,hit,hx⟩
    unfold universal at hit
    obtain ⟨ys,e,ok⟩ := examine_ok false q (writing (diagonal (diagonal i).cap).cap
      (diagonal i).page) (diagonal (diagonal i).cap).page
    rw [e] at hit
    cases hit
    exact ok x hx
  · rcases x with ⟨w,j,t⟩
    rintro ⟨p,s,init,path,view⟩
    obtain ⟨ls,replayed⟩ := reach_replay path
    obtain ⟨m,n,encode⟩ := writing_surj w
    let b : Address := ⟨m,ls.length⟩
    let a : Address := ⟨tri (b.cap+b.page)+b.page,n⟩
    have noerr := forest_total (c:=j) (s:=s) ⟨s,init.1,.initial⟩ false q.target ls.length
    have mem := forest_complete (h := q.target) (s:=s) (d:=ls.length) (t:=t)
      ⟨ls,Nat.le_refl _,replayed,view⟩
    refine ⟨tri (a.cap+a.page)+a.page, (forest false q.target s ls.length).states.map (Hit.mk w j), ?_, ?_⟩
    · rw [fair]
      unfold universal
      have e : diagonal a.cap = b := fair b
      change Json.parse w = .ok j at p
      simp only [e,a,b,encode,examine,p,start_iff.mpr init,checked,noerr,Bool.false_eq_true,if_false]
    · exact List.mem_map.mpr ⟨t,mem,rfl⟩

end Joint
