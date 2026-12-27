import Rules.FriendlyReviewHistory
namespace Rule.Friendly.Evidence.Log
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

def stableFields := ["loop","day","phase","loc","dead","tokens","attached","locked","free",
    "blocked","territory","inLoop"]
def ordered : E → Bool
  | .field .now k => stableFields.contains k
  | .lit _ => true
  | .var k => usedVars.contains k
  | .bind _ x y | .bin _ x y => ordered x && ordered y
  | .fold _ _ xs z b | .cond xs z b => ordered xs && ordered z && ordered b
  | .un _ x => ordered x
  | _ => false
def Stable (s t : Row) := ∀ k ∈ stableFields, s.lookup k = t.lookup k
def SameVars (x y : Row) := ∀ k ∈ usedVars, x.lookup k = y.lookup k

theorem SameVars.push {x y} (h : SameVars x y) (k : String) (u : V) :
    SameVars ((k,u)::x) ((k,u)::y) := by
  intro a m
  simp only [List.lookup_cons,h a m]

theorem stable_eval {s t : Snapshot} {lib env alt e} (keep : Stable s.now t.now) (eq : SameVars env alt)
    (safe : ordered e) : eval lib s env e = eval lib t alt e := by
  induction e generalizing env alt with
  | lit x => rw [eval,eval]
  | field w k =>
    cases w with
    | now =>
      have valid : k ∈ stableFields := by simpa [ordered] using safe
      rw [eval,eval,readAt,readAt,keep _ valid]
    | _ => cases safe
  | var k =>
    have m : k ∈ usedVars := by simpa [ordered] using safe
    rw [eval,eval,eq _ m]
  | call _ _ _ => cases safe
  | un op x ih => rw [eval,eval,ih eq safe]
  | bin op x y ih jh =>
    simp only [ordered,Bool.and_eq_true] at safe
    rw [eval,eval,ih eq safe.1,jh eq safe.2]
  | cond g a b ih jh kh =>
    simp only [ordered,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih eq safe.1.1,jh eq safe.1.2,kh eq safe.2]
  | bind k x body ih jh =>
    simp only [ordered,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih eq safe.1,jh (eq.push k _) safe.2]
  | fold name key source start body ih jh kh =>
    simp only [ordered,Bool.and_eq_true] at safe
    rw [eval,eval]
    simp only [ih eq safe.1.1,jh eq safe.1.2,kh ((eq.push key _).push name _) safe.2]

theorem no_aux : ordered (conditions false item) := by decide +kernel
theorem item_vars (x : Pair) (p : V) (i : Nat) : SameVars (argsAt x i) (itemValues x p []) := by
  have clean : ∀ k ∈ usedVars, k ≠ "前缀号" ∧ k ≠ "查询" ∧ k ≠ "累计.候选项" := by decide +kernel
  intro k m
  obtain ⟨a,b,c⟩ := clean k m
  simp only [itemValues,argsAt,List.lookup_cons,List.lookup_nil,
    show (k == "前缀号") = false by simp [a],show (k == "查询") = false by simp [b],
    show (k == "累计.候选项") = false by simp [c]]

theorem seen_fields : sections.all
    (fun k => (grant program.schema 200 .past k).isSome) := by decide +kernel

def pastRow := visibleRow program.schema 200 .past

theorem past_lookup (r : Row) {k} (m : k ∈ sections) : (pastRow r).lookup k = r.lookup k := by
  obtain ⟨_,permit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp seen_fields k m)
  exact visible_lookup permit _

theorem now_lookup (s : State) {k} (m : k ∈ sections) :
    (atPoint s 200).now.lookup k = s.now.lookup k := by
  obtain ⟨_,permit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all_read k m)
  exact visible_lookup permit _

theorem stamp_stable {s t} (h : Stable s t) : stampAt s = stampAt t := by
  rw [stampAt,stampAt,h "loop" (by decide),h "day" (by decide),h "phase" (by decide)]

theorem stamp_past (r : Row) : stampAt (pastRow r) = stampAt r :=
  stamp_stable (fun _ m => past_lookup _ ((by decide : stableFields ⊆ sections) m))

theorem stamp_now (s : State) : stampAt (atPoint s 200).now = stampAt s.now :=
  stamp_stable (fun _ m => now_lookup _ ((by decide : stableFields ⊆ sections) m))

theorem from_witness {s : State} {x p r} (w : Witness (atPoint s 200) x p r)
    (old : Row) (i : Nat) (same : Stable old s.now) :
    eval menuLib (plain (pastRow old)) (argsAt x i) (conditions false item) = .ok r.c.now.facts := by
  have board : Stable (pastRow old) (atPoint s 200).now := by
    intro k m
    have mem := (by decide : stableFields ⊆ sections) m
    rw [past_lookup _ mem,now_lookup _ mem,same _ m]
  exact (stable_eval (s := plain (pastRow old)) (t := atPoint s 200)
    board (item_vars x p i) no_aux).trans (w.facts [])

theorem scan_snoc {s u l} (edge : step program s l = .ok u)
    (x : Pair) (same : stampAt u.now = stampAt s.now)
    {out} (row : onRow menuLib x s.log.length (pastRow u.now) = .ok out) :
    projected menuLib x (atPoint u 200).now (atPoint u 200).past =
      projected menuLib x (atPoint s 200).now (atPoint s 200).past ++ [out] := by
  obtain ⟨n,_,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,_,added⟩ := executed_event run
  have past : (atPoint u 200).past = (atPoint s 200).past ++ [pastRow u.now] := by
    simp only [atPoint,restrict,snapshot,added,List.map_append,List.map_cons,List.map_nil]
    rfl
  have len : (atPoint s 200).past.length = s.log.length := by
    simp only [atPoint,restrict,snapshot,List.length_map]
  rw [past,snoc,len]
  simp only [projected,contribution,stamp_now,stamp_past,same,row,beq_self_eq_true,if_true]
  rfl

theorem inject {xs ys : List Retry.Record}
    (eq : xs.map (Retry.row candidateT) = ys.map (Retry.row candidateT)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      rw [ih b]
      congr 1
      rcases x with ⟨⟨ex,facts⟩,r⟩
      rcases y with ⟨⟨ey,info⟩,u⟩
      cases r <;> cases u <;> simp [Retry.row,Retry.point,Retry.opt] at a <;>
        simp [a]

def Marker (row : Row) (i : Nat) (key : Option V) :=
  match key with
  | some k => row.lookup "friendRejected" = some (V.just (.pair (.n i) k))
  | none => row.lookup "friendRejected" = some (V.null refusalT) ∨
      ∃ n k, n ≠ i ∧ row.lookup "friendRejected" = some (V.just (.pair (.n n) k))

theorem event_at {r i k} (x : Pair) (h : Marker r i k) :
    eval menuLib (plain (pastRow r)) (argsAt x i) entryEvent = .ok (Retry.opt candidateT k) := by
  have seen : (plain (pastRow r)).now.lookup "friendRejected" = r.lookup "friendRejected" :=
    past_lookup _ (by decide)
  cases k with
  | some k =>
    change r.lookup "friendRejected" = some _ at h
    simp [entryEvent,both,E.eq,E.first,E.second,present,Casting.get,f,v,eval.eq_3,eval.eq_2,
        eval.eq_4,eval.eq_5,eval.eq_6,readAt,seen,h,argsAt,need,Bind.bind,Except.bind,Unary.apply,
        Binary.apply,List.lookup_cons,Retry.opt,emptyUse,E.n,E.key,Deal.seat,Casting.card,Deal.area,E.pair,
        E.empty,Round.args0,txt,E.b,eval.eq_1,Pure.pure,Except.pure]
  | none =>
    rcases h with e|⟨n,k,ne,e⟩ <;>
      simp [entryEvent,both,E.eq,E.first,E.second,present,Casting.get,f,v,eval.eq_3,eval.eq_2,
        eval.eq_4,eval.eq_5,eval.eq_6,readAt,seen,e,argsAt,need,Bind.bind,Except.bind,Unary.apply,
        Binary.apply,List.lookup_cons,Retry.opt,emptyUse,E.n,E.key,Deal.seat,Casting.card,Deal.area,E.pair,
        E.empty,Round.args0,txt,E.b,eval.eq_1,Pure.pure,Except.pure] <;> try simp [ne]

theorem actual_row {r i k x facts ex}
    (marker : Marker r i k)
    (fields : eval menuLib (plain (pastRow r)) (argsAt x i) (conditions false item) = .ok facts)
    (slot : eval menuLib (plain (pastRow r)) (argsAt x i) Stock.meter = .ok (.n ex)) :
    onRow menuLib x i (pastRow r) = .ok (Retry.row candidateT ⟨⟨ex,facts⟩,k⟩) := by
  rw [onRow,direct,E.pair,E.pair,eval.eq_5,eval.eq_5,fields,slot,event_at x marker]
  rfl

end Rule.Friendly.Evidence.Log
