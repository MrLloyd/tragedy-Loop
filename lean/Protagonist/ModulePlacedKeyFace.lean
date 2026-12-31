import Protagonist.ModulePlacedRoles
import Protagonist.ModuleOriginsNotice

/-! 对模仿犯、临时工及替名，未绑定的名字池也不能凭空引入密钥。 -/
namespace Joint.ModuleSupport.Real
open Rule SlotRelation CastStage
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000

variable {z : Seed} {g : Input} {d : Digits} {m : String} {b : Panel} {a : String} {r : Slot}

theorem Cast.native_options (h : Cast z g d) (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (mem : r ∈ (exactScope z g d).options a) : Native z.m r := by
  have found : r ∈ pool g (originalName d (host a)) := by
    obtain ⟨_,_,dec⟩ := h.pos
    change r ∈ (match (whole g d).lookup (originalName d (host a)) with
      | some s => [s] | none => pool g (originalName d (host a))) at mem
    split at mem
    · rename_i x val
      obtain rfl := List.mem_singleton.mp mem
      apply pooled dec
      obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp val
      rw [eq];simp
    · exact mem
  obtain ⟨p,load⟩ := loaded
  unfold pool at found
  split at found
  · obtain ⟨k,v,rfl⟩ := List.mem_map.mp found
    exact ⟨List.mem_append_right _ ((load_data load).2.1 v),fun _ e => by contradiction⟩
  rcases List.mem_append.mp found with ordinary|common
  · exact load_native h load _ ordinary
  obtain rfl := List.mem_singleton.mp common
  exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩

theorem initial_native (p : Scope) (native : Native m r) (a : String) : Native m (p.initial a r) := by
  change Native m (if p.m == "BTX+" && p.target == some (host a) then ⟨"因果残片",none,[]⟩ else r)
  split
  · exact ⟨by simp [nativeRoles],fun _ e => by contradiction⟩
  · exact native

theorem native_key (p : Scope) (native : Native m r) (key : p.current b a r = "密钥") : m = "LL" := by
  have ok : Native m (p.face a r) := by
    rw [Scope.face]
    split
    · exact ⟨by simp [civilian,nativeRoles],fun _ e => by contradiction⟩
    · exact initial_native p native a
  have bad : (p.face a r).front = "密钥" → m = "LL" :=
    fun e => key_module (e ▸ ok.1)
  rw [Scope.current] at key
  split at key <;> try contradiction
  split at key <;> try contradiction
  rw [Scope.dealt] at key
  split at key <;> try contradiction
  split at key
  · cases e : (p.face a r).back with
    | none => rw [e] at key; exact bad key
    | some x =>
      rw [e] at key
      change x = "密钥" at key
      subst x
      exact key_module (ok.2 _ e).1
  · exact bad key

theorem Cast.message_key {c t} (h : Cast z g d)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (valid : Origins.IdentityOK c (exactScope z g d) d t)
    (eq : t.msg = ("揭示",[a,"密钥"])) : z.m = "LL" := by
  rw [Origins.IdentityOK,eq] at valid
  let p := exactScope z g d
  change (if Rule.Deal.characterNames.contains a then
      Origins.At p a (fun slot => reveals p (c.disclosure p.m p.plan.x t a) a "密钥" (p.current (c.disclosure p.m p.plan.x t a) a slot))
    else (p.m == "HSA" && "密钥" == (if p.plan.y == "HSA.R1" then "丧尸" else "平民")) = true) at valid
  split at valid
  · obtain ⟨base,head,seen⟩ := valid
    rcases Bool.or_eq_true_iff.mp seen with exactRole|fake
    · have present : base ∈ p.options a := by
        obtain ⟨tl,h⟩ := List.head?_eq_some_iff.mp head
        rw [h];simp
      exact native_key _ (h.native_options loaded present)
        (beq_iff_eq.mp exactRole).symm
    obtain ⟨x,_,occ⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp fake).2
    obtain ⟨w,present,front⟩ := List.any_eq_true.mp occ
    have ok := (initial_native (exactScope z g d) (h.native_options loaded present) x).1
    exact key_module ((beq_iff_eq.mp front) ▸ ok)
  · have bad := (Bool.and_eq_true_iff.mp valid).2
    split at bad <;> contradiction

end Joint.ModuleSupport.Real
