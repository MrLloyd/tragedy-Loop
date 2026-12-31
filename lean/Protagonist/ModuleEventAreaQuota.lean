import Protagonist.ModuleEventVirtual
import Protagonist.ModuleEventAreaKey

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 同批各分量的重数。虚位限于当事人中的仙人和双胞胎。
    没有按来源去重，也不以区域里的活者数代替请求数。 -/
open Rule.Space Rule.Death Delta
variable {p : Panel} {item : Item} {z : String} {vs ws : List V} {u₁ u₂ : Nat}
    {xs ov : List Death.Coord}


def CanShift (r : Seed) (g : Input) (d : Digits) (item : Item) (k : String) :=
  k ∈ item.names ∧ (k = "仙人" ∨ ∀ p, deathFace r g d p k = "双胞胎")

def targetOf : V → V
  | .pair _ w => w
  | _ => .b false

def directs (k : String) (vs : List V) := (vs.map targetOf).count (.just (cardV k))

structure Quota (r : Seed) (g : Input) (d : Digits) (p : Panel)
    (item : Item) (z : String) (num : Nat) (vs : List V) : Prop where
  nonempty : vs ≠ [] → 0 < num ∧ 1 ≤ p.areaPlot g.p.y z
  hero : ∀ i, heroReq i ∈ vs → 2 ≤ p.areaPlot g.p.y z
  limit : ∀ k ∈ p.living, directs k vs ≤ num
  fixed : ∀ k ∈ p.living, ¬CanShift r g d item k →
    directs k vs = if p.zone k = z then num else 0

theorem no_quota : Quota r g d p item z 0 [] := by
  constructor <;> simp [directs]

theorem Quota.append (h : Quota r g d p item z u₁ vs)
    (j : Quota r g d p item z u₂ ws) : Quota r g d p item z (u₁+u₂) (vs++ws) := by
  have join (k) : directs k (vs++ws) = directs k vs + directs k ws := by
    rw [directs,List.map_append,List.count_append];rfl
  constructor
  · intro ne
    by_cases left : vs = []
    · have ok := j.nonempty (by intro right; simp [left,right] at ne)
      exact ⟨by omega,ok.2⟩
    · have ok := h.nonempty left
      exact ⟨by omega,ok.2⟩
  · intro n mem
    exact (List.mem_append.mp mem).elim (h.hero n) (j.hero n)
  · intro k live
    rw [join];exact Nat.add_le_add (h.limit _ live) (j.limit _ live)
  · intro k live norm
    rw [join,h.fixed _ live norm,j.fixed _ live norm];split <;> rfl

theorem Quota.perm (h : Quota r g d p item z u₁ vs)
    (same : ws.Perm vs) : Quota r g d p item z u₁ ws := by
  have eq (k) : directs k ws = directs k vs := (same.map targetOf).count_eq _
  constructor
  · intro ne
    exact h.nonempty (by intro empty;subst vs;exact ne (List.Perm.eq_nil same))
  · intro n hit; exact h.hero n (same.mem_iff.mp hit)
  · intro k live; rw [eq];exact h.limit _ live
  · intro k live norm; rw [eq];exact h.fixed _ live norm

theorem target_counts (k : String) (xs : List Death.Coord) (i : Nat) :
    directs k (xs.map (actorReq i)) = (xs.map Prod.fst).count k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [directs,List.map_cons,actorReq,targetOf,List.count_cons,beq_iff_eq,cardV,
      V.just.injEq,V.key.injEq,true_and] at ih ⊢
    rw [ih]

theorem fixed_pos (ov : List Death.Coord) (x : Death.Coord) (h : ∀ u ∈ ov, u.1 ≠ x.1) :
    effectivePos ov x = x.2 := by
  induction ov with
  | nil => rfl
  | cons v ov ih =>
    rw [effectivePos,List.foldl_cons,selectPos,if_neg (by simp [h v List.mem_cons_self])]
    exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem one_quota (actual : ActualLocations p xs) (nd : (xs.map Prod.fst).Nodup)
    (virtual : ∀ u ∈ ov, CanShift r g d item u.1)
    (on : 1 ≤ p.areaPlot g.p.y z) (i : Nat) :
    Quota r g d p item z 1 (stratified (p.areaPlot g.p.y z) i
      ((xs.filter (fun x => effectivePos ov x == z)).map (actorReq i))) := by
  let ys := xs.filter (fun x => effectivePos ov x == z)
  let names := ys.map Prod.fst
  have unique : names.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
  let extra := if 2 ≤ p.areaPlot g.p.y z then [heroReq i] else []
  have read (k) : directs k (ys.map (actorReq i) ++ extra) = names.count k := by
    rw [directs,List.map_append,List.count_append,←show directs k (ys.map (actorReq i)) =
      ((ys.map (actorReq i)).map targetOf).count (.just (cardV k)) from rfl,target_counts]
    unfold extra; split <;> simp [heroReq,targetOf,names]
  rw [stratified,if_pos on]
  constructor
  · exact fun _ => ⟨Nat.zero_lt_one,on⟩
  · intro j m
    apply Classical.byContradiction; intro lower
    simp [lower,heroReq,actorReq] at m
  · intro k _
    rw [read]
    by_cases mem : k ∈ names
    · rw [occurs_once unique mem];exact Nat.le_refl _
    · rw [List.count_eq_zero_of_not_mem mem];exact Nat.zero_le _
  · intro k live norm
    rw [read]
    have pos (x : Death.Coord) (eq : x.1 = k) : effectivePos ov x = x.2 :=
      fixed_pos _ _ (fun u mem same => norm ((same.trans eq) ▸ virtual u mem))
    split
    · rename_i same
      exact occurs_once unique (List.mem_map.mpr ⟨(k,z),List.mem_filter.mpr
        ⟨(actual _ _).mpr ⟨live,same⟩,by rw [pos _ rfl];simp⟩,rfl⟩)
    · rename_i diff
      apply List.count_eq_zero_of_not_mem
      intro mem
      obtain ⟨⟨b,u⟩,hit,eq⟩ := List.mem_map.mp mem
      change b = k at eq; subst b
      obtain ⟨member,loc⟩ := List.mem_filter.mp hit
      rw [pos _ rfl] at loc
      exact diff (((actual _ _).mp member).2.trans (beq_iff_eq.mp loc))

end Joint.ModuleSupport.Origin.Track
