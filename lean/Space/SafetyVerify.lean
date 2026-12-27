import Space.SafetySnapshot
import Calculus.Verify
namespace Rule.Space.Safety
open Cost Machine

private theorem each_item {α : Type} {xs : List α} {f : α → Unit → Result (ForInStep Unit)}
    {out} (h : forIn xs () f = .ok out)
    (P : α → Prop) (proof : ∀ a z, f a () = .ok z → z = .yield () ∧ P a) :
    ∀ a ∈ xs, P a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨z,eq,rest⟩ := ok_bind h
    obtain ⟨rfl,yes⟩ := proof x z eq
    exact List.forall_mem_cons.mpr ⟨yes,ih rest⟩

private theorem each_check {α : Type} {xs : List α} {f : α → Result Unit}
    {out} (h : xs.forM f = .ok out) : ∀ a ∈ xs, f a = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forM] at h
    obtain ⟨_,eq,rest⟩ := ok_bind h
    exact List.forall_mem_cons.mpr ⟨eq,ih rest⟩

private theorem retained (a : Nat) (xs acc : List Nat) (mem : a ∈ xs ∨ a ∈ acc) :
    a ∈ List.eraseDups.loop xs acc := by
  induction xs generalizing acc with
  | nil => simpa [List.eraseDups.loop] using mem
  | cons x xs ih =>
    rw [List.eraseDups.loop]
    split
    · rename_i hit
      apply ih
      simp only [List.mem_cons] at mem
      rcases mem with (h|h)|h
      · subst a
        exact .inr (by simpa using hit)
      · exact .inl h
      · exact .inr h
    · apply ih
      simp only [List.mem_cons] at mem ⊢
      exact mem.elim (fun h => h.elim (fun e => .inr (.inl e)) Or.inl)
        (fun h => .inr (.inr h))

theorem verify_for {p n} (h : verify p = .ok ()) (mem : n ∈ p.nodes) :
    Closed p.schema n.point p.library ∧ verifyNode p n = .ok () := by
  unfold verify at h
  obtain ⟨_,pts,nodes⟩ := ok_bind h
  have aud := each_item pts (fun pt => Book.audit ⟨p.schema,pt,p.library⟩ = .ok ()) (by
    intro pt z hz
    obtain ⟨_,e,y⟩ := ok_bind hz
    cases y
    exact ⟨rfl,e⟩)
  exact ⟨(audit_sound (aud n.point (retained _ _ [] (.inl (List.mem_map.mpr ⟨n,mem,rfl⟩))))).2.1,
    each_check nodes _ mem⟩

theorem expect_type {p n layout path x t} (h : expect p n layout path x t = .ok ()) :
    infer p.schema n.point p.library layout (n.key ++ "/" ++ path) x = .ok t := by
  unfold expect at h
  obtain ⟨a,eq,k⟩ := ok_bind h
  split at k <;> try contradiction
  rename_i same
  simp at same
  exact same ▸ eq

def Writes (p : Program) (n : Node) (layout : Layout) (writes : List (String × E)) :=
  (writes.map Prod.fst).Nodup ∧ ∀ k x, (k,x) ∈ writes →
    ∃ t, allow p.schema n.point k = some t ∧ expect p n layout k x t = .ok ()

def Destinations (p : Program) (k : String) : Control.Work → Prop
  | .run f => destination p k f = .ok ()
  | .together f fs => ∀ d ∈ f::fs, destination p k d = .ok ()
  | .resume a b => destination p k a = .ok () ∧ destination p k b = .ok ()

def CheckedExit (p : Program) (n : Node) (layout : Layout) : Machine.Exit → Prop
  | .push b => ∀ w ∈ b.push [], Destinations p n.key w
  | .pop => True
  | .ret x => expect p n layout "中断" x .bit = .ok ()
  | .endGame x => expect p n layout "胜者" x groupT = .ok ()

structure Checked (p : Program) (n : Node) (layout : Layout) : Prop where
  library : Closed p.schema n.point p.library
  guard : expect p n [] "守卫" n.guard .bit = .ok ()
  discussion : expect p n [] "讨论席" n.talk groupT = .ok ()
  input : inputEnv p n = .ok layout
  raw : expect p n layout "消息" n.effect.messages outputT = .ok ()
  publish : expect p n [("原消息",outputT)] "分席" p.publish outputT = .ok ()
  pre : Writes p n layout n.effect.pre
  patch : Writes p n layout n.effect.patch
  exits : n.effect.exits ≠ [] ∧ ∀ g out, (g,out) ∈ n.effect.exits →
    expect p n layout "出口守卫" g .bit = .ok () ∧ CheckedExit p n layout out

end Rule.Space.Safety

namespace Rule.Space.Safety
open Cost Machine

theorem verify_checked {p n} (check : verify p = .ok ()) (mem : n ∈ p.nodes) :
    ∃ layout, Checked p n layout := by
  obtain ⟨closed,h⟩ := verify_for check mem
  unfold verifyNode at h
  obtain ⟨_,guard,h1⟩ := ok_bind h
  obtain ⟨_,talk,h2⟩ := ok_bind h1
  obtain ⟨layout,input,h3⟩ := ok_bind h2
  obtain ⟨_,raw,h4⟩ := ok_bind h3
  obtain ⟨_,pub,h5⟩ := ok_bind h4
  by_cases patchOk : (n.effect.patch.map Prod.fst).Nodup
  case neg => simp only [if_pos patchOk] at h5; contradiction
  simp only [patchOk,not_true_eq_false,if_false] at h5
  obtain ⟨_,_,h6⟩ := ok_bind h5
  by_cases preOk : (n.effect.pre.map Prod.fst).Nodup
  case neg => simp only [if_pos preOk] at h6; contradiction
  simp only [preOk,not_true_eq_false,if_false] at h6
  obtain ⟨_,_,h7⟩ := ok_bind h6
  obtain ⟨_,writes,h8⟩ := ok_bind h7
  by_cases exitsOk : n.effect.exits.isEmpty
  · simp only [if_pos exitsOk] at h8; contradiction
  simp only [if_neg exitsOk] at h8
  obtain ⟨_,_,h9⟩ := ok_bind h8
  obtain ⟨_,exits,_⟩ := ok_bind h9
  have safe := each_item writes (fun e => ∃ t, allow p.schema n.point e.1 = some t ∧
    expect p n layout e.1 e.2 t = .ok ()) (by
    rintro ⟨k,x⟩ z hz
    obtain ⟨t,allowed,hx⟩ := ok_bind hz
    obtain ⟨_,ok,hz⟩ := ok_bind hx
    cases hz
    exact ⟨rfl,t,need_hit allowed,ok⟩)
  refine ⟨layout,closed,guard,talk,input,raw,pub,
    ⟨preOk,fun k x h => safe (k,x) (List.mem_append_left _ h)⟩,
    ⟨patchOk,fun k x h => safe (k,x) (List.mem_append_right _ h)⟩,
    by simpa using exitsOk,?_⟩
  have outs := each_item exits (fun e => expect p n layout "出口守卫" e.1 .bit = .ok () ∧
    CheckedExit p n layout e.2) (by
    rintro ⟨g,out⟩ z hz
    obtain ⟨_,yes,go⟩ := ok_bind hz
    cases out with
    | pop => cases go; exact ⟨rfl,yes,trivial⟩
    | ret cut | endGame cut =>
      obtain ⟨_,ok,q⟩ := ok_bind go
      cases q
      exact ⟨rfl,yes,ok⟩
    | push block =>
      obtain ⟨_,all,q⟩ := ok_bind go
      cases q
      refine ⟨rfl,yes,each_item all (Destinations p n.key) ?_⟩
      intro w z hz
      cases w with
      | run f =>
        obtain ⟨_,ok,q⟩ := ok_bind hz
        cases q
        exact ⟨rfl,ok⟩
      | resume a b =>
        obtain ⟨_,ok,q⟩ := ok_bind hz
        obtain ⟨_,more,q⟩ := ok_bind q
        cases q
        exact ⟨rfl,ok,more⟩
      | together f fs =>
        obtain ⟨_,wf,q⟩ := ok_bind hz
        cases q
        refine ⟨rfl,each_item wf (fun a => destination p n.key a = .ok ()) ?_⟩
        intro a y e
        obtain ⟨_,ok,q⟩ := ok_bind e
        cases q
        exact ⟨rfl,ok⟩)
  exact fun g out h => outs (g,out) h
end Rule.Space.Safety
