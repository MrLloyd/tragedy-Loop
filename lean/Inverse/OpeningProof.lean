import Inverse.Solve

/-! 首盘构造页的核验。投影前保留每份制作本身，合并原始对角线后证明全域等价。
    直接构造页的有限覆盖另见 docs/inverse/construction.md。 -/
namespace Inverse.OpeningProof
open Lean Rule Rule.Machine

def tryPaths (a : Audience) (h : String) (c : Json) (r : Row) (s : State) :
    List (List Label) → Hits
  | [] => []
  | p :: rest =>
    match replay Round.program s p with
    | .error _ => tryPaths a h c r s rest
    | .ok t =>
      match checkState a h c r t with
      | [] => tryPaths a h c r s rest
      | x :: xs => x :: xs

/-- 在任一整条合法路径上同时匹配全部授权席。首次命中或投影报错后停止。 -/
def verify (a : Audience) (h : String) (paths : List (List Label)) (w : String) : Hits :=
  match Json.parse w with
  | .error _ => []
  | .ok c =>
    match Casting.parse c with
    | .error _ => []
    | .ok r =>
      match start c with
      | .error e => [.error e]
      | .ok s => tryPaths a h c r s paths

def combined (a : Audience) (h : String) (paths : List (List Label))
    (ws : List String) (d : Nat) : Hits :=
  ws.flatMap (verify a h paths) ++ roundHits a h d

/-- 明确保留同一配置的证据，以免不同写法在投影前被剧本键合并。 -/
def Realizes (a : Audience) (h : String) (x : Witness) : Prop :=
  ∃ w r s t, Json.parse w = .ok x.config ∧ Casting.parse x.config = .ok r ∧
    start x.config = .ok s ∧ Reach Round.program s t ∧
    observeHistory a x.config t = .ok h ∧ scriptKey r = x.key

private theorem hit_iff {a h c r t x} :
    Except.ok x ∈ checkState a h c r t ↔
    observeHistory a c t = .ok h ∧ x = ⟨scriptKey r,c⟩ := by
  unfold checkState
  cases observeHistory a c t with
  | error => simp
  | ok v => by_cases eq : v = h <;> simp [eq]

private theorem paths_sound {a h c r s paths x}
    (hit : Except.ok x ∈ tryPaths a h c r s paths) :
    ∃ p ∈ paths, ∃ t, replay Round.program s p = .ok t ∧ observeHistory a c t = .ok h ∧
      x = ⟨scriptKey r,c⟩ := by
  induction paths with
  | nil => simp [tryPaths] at hit
  | cons p rest ih =>
    have tail (m : Except.ok x ∈ tryPaths a h c r s rest) :
        ∃ q ∈ p :: rest, ∃ t, replay Round.program s q = .ok t ∧
          observeHistory a c t = .ok h ∧ x = ⟨scriptKey r,c⟩ := by
      obtain ⟨q,hq,hx⟩ := ih m
      exact ⟨q,List.mem_cons_of_mem p hq,hx⟩
    rw [tryPaths] at hit
    cases hr : replay Round.program s p with
    | error => rw [hr] at hit; exact tail hit
    | ok t =>
      rw [hr] at hit
      cases hc : checkState a h c r t with
      | nil => simp only [hc] at hit; exact tail hit
      | cons y ys =>
        simp only [hc] at hit
        exact ⟨p,List.mem_cons_self,t,hr,hit_iff.mp (by rw [hc]; exact hit)⟩

private theorem verify_path {a h paths w x} (hit : Except.ok x ∈ verify a h paths w) :
    ∃ r s t, ∃ p ∈ paths, Json.parse w = .ok x.config ∧ Casting.parse x.config = .ok r ∧
      start x.config = .ok s ∧ replay Round.program s p = .ok t ∧
      observeHistory a x.config t = .ok h ∧ scriptKey r = x.key := by
  unfold verify at hit
  cases hw : Json.parse w with
  | error => simp [hw] at hit
  | ok c =>
    cases hr : Casting.parse c with
    | error => simp [hw,hr] at hit
    | ok r =>
      cases hs : start c with
      | error => simp [hw,hr,hs] at hit
      | ok s =>
        simp only [hw,hr,hs] at hit
        obtain ⟨p,hp,t,ht,hv,rfl⟩ := paths_sound hit
        exact ⟨r,s,t,p,hp,rfl,hr,hs,ht,hv,rfl⟩

theorem verify_witness {a h paths w x} (hit : Except.ok x ∈ verify a h paths w) :
    Realizes a h x := by
  obtain ⟨r,s,t,_,_,hw,hr,hs,ht,hv,hk⟩ := verify_path hit
  exact ⟨w,r,s,t,hw,hr,hs,replay_reach ht,hv,hk⟩

theorem verify_sound {a h paths w key} (hit : found (verify a h paths w) key) :
    Solution a h key := by
  obtain ⟨c,hc⟩ := hit
  obtain ⟨u,r,s,t,hu,hr,hs,ht,hv,hk⟩ := verify_witness hc
  obtain ⟨hd,valid⟩ := (Casting.legal_iff c r).mp hr
  exact ⟨u,c,r,s,t,hu,hd,valid,hs,ht,hv,hk⟩

/-- 强于按键覆盖，原有对角线能返回原证人中的那一份 JSON。 -/
theorem round_witness {a h x} :
    (∃ d, Except.ok x ∈ roundHits a h d) ↔ Realizes a h x := by
  constructor
  · rintro ⟨d,m⟩
    obtain ⟨n,_,hit⟩ := List.mem_flatMap.mp m
    unfold cell at hit
    cases hw : Json.parse (decode n) with
    | error => simp [hw] at hit
    | ok c =>
      cases hr : Casting.parse c with
      | error => simp [hw,scan,hr] at hit
      | ok r =>
        cases hs : start c with
        | error => simp [hw,scan,hr,hs] at hit
        | ok s =>
          simp only [hw,scan,hr,hs,List.mem_flatMap] at hit
          obtain ⟨t,ht,hx⟩ := hit
          obtain ⟨hv,rfl⟩ := hit_iff.mp hx
          exact ⟨decode n,r,s,t,hw,hr,hs,layers_iff.mp ⟨d-n,ht⟩,hv,rfl⟩
  · rintro ⟨w,r,s,t,hw,hr,hs,ht,hv,hk⟩
    obtain ⟨k,m⟩ := layers_iff.mpr ht
    refine ⟨encode w+k,List.mem_flatMap.mpr ⟨encode w,List.mem_range.mpr (by omega),?_⟩⟩
    simp only [cell,decode_encode,hw,scan,hr,hs,Nat.add_sub_cancel_left]
    exact List.mem_flatMap.mpr ⟨t,m,hit_iff.mpr ⟨hv,by rw [hk]⟩⟩

theorem combined_witness {a h x} (paths : List (List Label)) (pages : Nat → List String) :
    (∃ d, Except.ok x ∈ combined a h paths (pages d) d) ↔ Realizes a h x := by
  constructor
  · rintro ⟨d,m⟩
    rcases List.mem_append.mp m with fast | slow
    · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp fast
      exact verify_witness hit
    · exact round_witness.mp ⟨d,slow⟩
  · intro hx
    obtain ⟨d,m⟩ := round_witness.mpr hx
    exact ⟨d,List.mem_append_right _ m⟩

theorem combined_exact {a h key} (paths : List (List Label)) (pages : Nat → List String) :
    (∃ d, key ∈ keys (combined a h paths (pages d) d)) ↔ Solution a h key := by
  simp only [mem_keys]
  constructor
  · rintro ⟨d,c,m⟩
    rcases List.mem_append.mp m with fast | slow
    · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp fast
      exact verify_sound ⟨c,hit⟩
    · exact exact_solution.mp ⟨d,c,slow⟩
  · intro hs
    obtain ⟨d,c,m⟩ := exact_solution.mpr hs
    exact ⟨d,c,List.mem_append_right _ m⟩

/-- 先从命中配置恢复正式制作行并投影，再按新键去重。保留上游错误。 -/
def projectHits (P : Row → String) (xs : Hits) : Hits :=
  xs.map fun x => x.bind fun w => (Casting.parse w.config).map fun r => ⟨P r,w.config⟩

def ProjectedSolution (P : Row → String) (a : Audience) (h key : String) : Prop :=
  ∃ w c r s t, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
    Casting.Valid r ∧ start c = .ok s ∧ Reach Round.program s t ∧
    observeHistory a c t = .ok h ∧ P r = key

theorem projected_iff {P xs key} :
    key ∈ keys (projectHits P xs) ↔
    ∃ x, Except.ok x ∈ xs ∧ ∃ r, Casting.parse x.config = .ok r ∧ P r = key := by
  rw [mem_keys]
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp m
    cases y with
    | error => contradiction
    | ok x =>
      cases hr : Casting.parse x.config with
      | error => simp [Except.bind,hr,Except.map] at eq
      | ok r =>
        simp [Except.bind,hr,Except.map] at eq
        exact ⟨x,hy,r,hr,eq.1⟩
  · rintro ⟨x,hx,r,hr,rfl⟩
    exact ⟨x.config,List.mem_map.mpr ⟨.ok x,hx,by simp [Except.bind,hr,Except.map]⟩⟩

/-- 若指定路径可以命中，提前停止只可能是已命中同一制作或出现了投影错误。 -/
private theorem paths_complete {a h c s t p paths} (r : Row) (hp : p ∈ paths)
    (ht : replay Round.program s p = .ok t) (hv : observeHistory a c t = .ok h) :
    Except.ok ⟨scriptKey r,c⟩ ∈ tryPaths a h c r s paths ∨
    ∃ e, Except.error e ∈ tryPaths a h c r s paths := by
  induction paths with
  | nil => simp at hp
  | cons q qs ih =>
    rw [tryPaths]
    cases hq : replay Round.program s q with
    | error =>
      simp only [hq]
      apply ih
      exact (List.mem_cons.mp hp).resolve_left (by rintro rfl; rw [ht] at hq; contradiction)
    | ok u =>
      simp only [hq,checkState]
      cases hu : observeHistory a c u with
      | error e => simp [hu]
      | ok v =>
        by_cases he : v = h
        · simp [hu,he]
        · simp only [hu,if_neg he]
          apply ih
          refine (List.mem_cons.mp hp).resolve_left ?_
          rintro rfl
          rw [ht] at hq
          cases hq
          rw [hv] at hu
          exact he (Except.ok.inj hu.symm)

/-- 有限页直接等价。无错前提由调用方读取结果时逐项检查，禁止将错误当作未命中。 -/
theorem page_iff {a h key} (P : Row → String) (paths : List (List Label)) (ws : List String)
    (clean : ∀ e, Except.error e ∉ projectHits P (ws.flatMap (verify a h paths))) :
    key ∈ keys (projectHits P (ws.flatMap (verify a h paths))) ↔
    ∃ w ∈ ws, ∃ c r s t, ∃ p ∈ paths, Json.parse w = .ok c ∧ Casting.decode c = .ok r ∧
      Casting.Valid r ∧ start c = .ok s ∧ replay Round.program s p = .ok t ∧
      observeHistory a c t = .ok h ∧ P r = key := by
  rw [projected_iff]
  constructor
  · rintro ⟨x,m,r,hr,hk⟩
    obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp m
    obtain ⟨r',s,t,p,hp,hw,hr',hs,ht,hv,_⟩ := verify_path hit
    rw [hr] at hr'
    cases hr'
    obtain ⟨hd,valid⟩ := (Casting.legal_iff x.config r).mp hr
    exact ⟨w,mw,x.config,r,s,t,p,hp,hw,hd,valid,hs,ht,hv,hk⟩
  · rintro ⟨w,mw,c,r,s,t,p,hp,hw,hd,valid,hs,ht,hv,hk⟩
    have hr := (Casting.legal_iff c r).mpr ⟨hd,valid⟩
    have eq : verify a h paths w = tryPaths a h c r s paths := by
      simp [verify,hw,hr,hs]
    rcases paths_complete r hp ht hv with m | ⟨e,m⟩ <;> rw [← eq] at m
    · exact ⟨⟨scriptKey r,c⟩,List.mem_flatMap.mpr ⟨w,mw,m⟩,r,hr,hk⟩
    · exact False.elim (clean e (List.mem_map.mpr
        ⟨.error e,List.mem_flatMap.mpr ⟨w,mw,m⟩,rfl⟩))

/-- 对任意制作行投影及任意逐阶段构造页成立，无需假设生成器已穷尽。 -/
theorem projected_exact {a h key} (P : Row → String) (paths : List (List Label))
    (pages : Nat → List String) :
    (∃ d, key ∈ keys (projectHits P (combined a h paths (pages d) d))) ↔
      ProjectedSolution P a h key := by
  simp only [projected_iff]
  constructor
  · rintro ⟨d,x,m,r,hr,hk⟩
    obtain ⟨w,r',s,t,hw,hr',hs,ht,hv,_⟩ := (combined_witness paths pages).mp ⟨d,m⟩
    rw [hr] at hr'
    cases hr'
    obtain ⟨hd,valid⟩ := (Casting.legal_iff x.config r).mp hr
    exact ⟨w,x.config,r,s,t,hw,hd,valid,hs,ht,hv,hk⟩
  · rintro ⟨w,c,r,s,t,hw,hd,valid,hs,ht,hv,hk⟩
    have hr := (Casting.legal_iff c r).mpr ⟨hd,valid⟩
    have real : Realizes a h ⟨scriptKey r,c⟩ := ⟨w,r,s,t,hw,hr,hs,ht,hv,rfl⟩
    obtain ⟨d,m⟩ := (combined_witness paths pages).mpr real
    exact ⟨d,_,m,r,hr,hk⟩

end Inverse.OpeningProof
