import Inverse.RecoverPlan
import Inverse.Distribution

/-! F2.获配。把正式表达的槽袋相等还原为逐张普通卡的填槽证据。
    来源由 Casting.source 在原环境中求值，允许唯一来源省写。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

abbrev allocLib := after checks "F2.获配"
abbrev assignedCard := v "分配卡"
abbrev assignedFace := faceOf assignedCard
abbrev normalCard := both (Casting.ordinary assignedCard) (neg assignedFace common)
abbrev takeSlot := E.cond normalCard
  (.one .seq (assignedFace.pair (source assignedCard))) (.empty .seq slotT)
abbrev filled := flat "分配卡" roster slotT takeSlot
abbrev allocEnv (raw : List V) : Row := ("槽表",.many .seq slotT raw) :: locals
abbrev cardEnv (raw : List V) (row prev : V) : Row :=
  ("分配卡",row) :: ("累计.分配卡",prev) :: allocEnv raw

def cardName : V → String
  | .pair (.key _ k) _ => k
  | _ => ""

def standard (name : String) := name != "模仿犯" && name != "局外人"

def decodeSlot (row : V) := (readSlot row).toOption.getD civilian

theorem decoded_slots {raw : List V} {ss : List Slot} (ok : raw.mapM readSlot = .ok ss) :
    raw.map decodeSlot = ss := by
  induction raw generalizing ss with
  | nil => cases ok; rfl
  | cons row rows ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u,hu,nxt⟩ := ok_bind ok
    obtain ⟨us,hus,eq⟩ := ok_bind nxt
    cases eq
    rw [List.map_cons,ih hus,decodeSlot,hu]
    rfl

theorem is_standard {row : V} (ty : Typed row castT) (r : Row) (raw : List V) (prev : V) :
    eval allocLib (validView r) (cardEnv raw row prev) (Casting.ordinary assignedCard) =
      .ok (.b (standard (cardName row))) := by
  obtain ⟨_,_,rfl,key,_⟩ := typed_pair ty
  obtain ⟨k,rfl⟩ := typed_key key
  simp [Casting.ordinary,assignedCard,cardEnv,v,no,E.has,klist,E.first,eval.eq_1,eval.eq_2,
    eval.eq_4,eval.eq_5,List.lookup_cons,need,Binary.apply,Unary.apply,
    Bind.bind,Except.bind,Pure.pure,Except.pure,standard,cardName]
  rw [Bool.eq_iff_iff]
  simp [List.contains_iff_mem,ne_eq,and_comm]

/-- 对每个普通卡保留 F2.获配 实际读取的表里身份、来源和该次求值的累积值。 -/
def Assigned (r : Row) (raw : List V) (row : V) (s : Slot) : Prop :=
  ∃ prev, let run := eval allocLib (validView r) (cardEnv raw row prev)
          (run (assignedFace.eq common) = .ok (.b true) ∧ s = civilian) ∨
          (∃ face src, run assignedFace = .ok face ∧
            run (source assignedCard) = .ok src ∧ run (assignedFace.eq common) = .ok (.b false) ∧
            readSlot (.pair face src) = .ok s)

theorem take_one {r : Row} {raw : List V} {row prev : V} {k t vs}
    (ty : Typed row castT)
    (step : eval allocLib (validView r) (cardEnv raw row prev) takeSlot = .ok (.many k t vs))
    (decodes : ∀ q ∈ vs, ∃ slot, readSlot q = .ok slot) :
    (standard (cardName row) = false ∧ vs = []) ∨
    (standard (cardName row) = true ∧
      ((vs = [] ∧ Assigned r raw row civilian) ∨
        ∃ q, vs = [q] ∧ Assigned r raw row (decodeSlot q))) := by
  obtain ⟨on,flag⟩ := cond_bit step
  unfold takeSlot at step
  rw [Death.eval_cond flag] at step
  unfold normalCard both at flag
  rw [Death.eval_cond (is_standard ty r raw prev)] at flag
  cases hs : standard (cardName row) with
  | false =>
    rw [hs,if_neg (by decide),E.b,eval.eq_1] at flag
    cases flag
    rw [if_neg (by decide),E.empty,eval.eq_1] at step
    cases step
    exact .inl ⟨rfl,rfl⟩
  | true =>
    refine .inr ⟨rfl,?_⟩
    rw [hs,if_pos rfl] at flag
    cases on
    · rw [if_neg (by decide),E.empty,eval.eq_1] at step
      cases step
      have h := Event.Evidence.flip_exact (b := assignedFace.eq common) (.inl rfl) flag
      exact .inl ⟨rfl,prev,.inl ⟨h,rfl⟩⟩
    · rw [if_pos rfl,E.one,eval.eq_4] at step
      obtain ⟨u,pair,one⟩ := ok_bind step
      rw [E.pair,eval.eq_5] at pair
      obtain ⟨face,hf,more⟩ := ok_bind pair
      obtain ⟨src,hs,eq⟩ := ok_bind more
      cases eq
      cases one
      have h := Event.Evidence.flip_exact (b := assignedFace.eq common) (.inl rfl) flag
      obtain ⟨u,hu⟩ := decodes _ List.mem_cons_self
      refine .inr ⟨_,rfl,prev,.inr ⟨face,src,hf,hs,h,?_⟩⟩
      rw [decodeSlot,hu]; rfl

variable {r : Row} {raw : List V} {cards : List V}

theorem filled_permutation (valid : Valid r)
    (read : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw)) :
    ∃ vs, eval allocLib (validView r) (allocEnv raw) filled = .ok (.many .seq slotT vs) ∧
      vs.Perm raw := by
  have ok := allocation_pass valid
  unfold allocationOK at ok
  rw [eval.eq_7,read] at ok
  change eval allocLib (validView r) (allocEnv raw) (both _ ((mask filled).eq (mask (v "槽表")))) =
    .ok (.b true) at ok
  obtain ⟨_,left,right⟩ := equal_values (checked_both ok).2
  rw [mask,eval.eq_4] at left
  obtain ⟨u,ev,bag⟩ := ok_bind left
  obtain ⟨_,_,vs,_,out,_⟩ := flat_trace ev
  subst u
  simp only [mask,v,allocEnv,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
    Bind.bind,Except.bind,Unary.apply,V.pack,arrange] at right bag
  rw [← right] at bag
  have eq := (V.many.inj (Except.ok.inj bag)).2.2
  exact ⟨vs,ev,(List.mergeSort_perm _ _).symm.trans (eq.symm ▸ List.mergeSort_perm raw _)⟩

/-- 逐卡组成获配表。空项只来自特殊角色及普通平民，后者有独立的平民证据。 -/
def Tracks (r : Row) (raw cards : List V) (pairs : List (String × Slot)) : Prop :=
  ∀ q ∈ pairs, ∃ row ∈ cards, cardName row = q.1 ∧ Assigned r raw row q.2

private theorem trace {zs : List V} {out : V} (ty : Elements cards castT)
    (run : cards.foldlM (fun z x => eval allocLib (validView r) (cardEnv raw x z)
      ((acc "分配卡").cat takeSlot)) (.many .seq slotT zs) = .ok out)
    (decodes : ∀ ys, out = .many .seq slotT ys → ∀ q ∈ ys, ∃ slot, readSlot q = .ok slot) :
    ∃ vs pairs n, out = .many .seq slotT (zs ++ vs) ∧
      List.map Prod.fst pairs = CastingPlan.ordinary (cards.map cardName) ∧
      (List.map Prod.snd pairs).Perm (vs.map decodeSlot ++ List.replicate n civilian) ∧
      Tracks r raw cards pairs := by
  induction cards generalizing zs with
  | nil =>
    cases run
    exact ⟨[],[],0,by rw [List.append_nil],rfl,List.Perm.nil,by simp [Tracks]⟩
  | cons row rows ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨_,prior,h⟩ := ok_bind step
    change eval allocLib (validView r)
      (("分配卡",row)::("累计." ++ "分配卡",.many .seq slotT zs)::allocEnv raw)
      (acc "分配卡") = _ at prior
    rw [read_acc] at prior
    cases prior
    obtain ⟨u,code,pair⟩ := ok_bind h
    cases u <;> try contradiction
    case many k t piece =>
      cases pair
      obtain ⟨vs,pairs,n,eq,keys,perm,track⟩ :=
        ih (zs := zs ++ piece) (fun _ m => ty _ (List.mem_cons_of_mem _ m)) rest
      have tail : Tracks r raw (row :: rows) pairs := by
        intro q mem
        obtain ⟨a,ma,h⟩ := track q mem
        exact ⟨a,List.mem_cons_of_mem _ ma,h⟩
      have head (s) (hs : Assigned r raw row s) :
          Tracks r raw (row :: rows) ((cardName row,s) :: pairs) := by
        intro q mem
        rcases List.mem_cons.mp mem with rfl|hm
        · exact ⟨row,List.mem_cons_self,rfl,hs⟩
        · exact tail q hm
      change pairs.map Prod.fst = (rows.map cardName).filter standard at keys
      rw [List.map_cons]
      change ∃ vs pairs n, out = V.many .seq slotT (zs ++ vs) ∧
        List.map Prod.fst pairs = (cardName row :: rows.map cardName).filter standard ∧ _
      have good := fun q (mem : q ∈ piece) => decodes _ eq q
        (List.mem_append_left _ (List.mem_append_right _ mem))
      rcases take_one (ty row List.mem_cons_self) code good with ⟨skip,rfl⟩ | ⟨active,next⟩
      · exact ⟨vs,pairs,n,by simpa using eq,by simp [skip,keys],perm,tail⟩
      · rcases next with ⟨rfl,hc⟩ | ⟨q,rfl,hq⟩
        · refine ⟨vs,(_,civilian) :: pairs,n+1,by simpa using eq,?_,?_,head _ hc⟩
          · simp [active,keys]
          · rw [List.map_cons,List.replicate_succ]
            exact List.perm_cons_append_cons civilian perm
        · refine ⟨q::vs,(_,decodeSlot q) :: pairs,n,by simpa using eq,?_,?_,head _ hq⟩
          · simp [active,keys]
          · exact List.Perm.cons _ perm

theorem traced (valid : Valid r) (read : (validView r).now.lookup "roster" =
    some (.many .seq castT cards)) {ss} (t : Decoded r slots slotT readSlot ss) :
    ∃ raw pairs n, eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw) ∧
      raw.mapM readSlot = .ok ss ∧
      List.map Prod.fst pairs = CastingPlan.ordinary (cards.map cardName) ∧
      (List.map Prod.snd pairs).Perm (ss ++ List.replicate n civilian) ∧
      Tracks r raw cards pairs := by
  obtain ⟨_,ev,ty⟩ := legal_field (k := "roster") (t := seqT castT) valid rfl
  rw [read] at ev
  cases ev
  obtain ⟨xs,eq,good⟩ := typed_many ty
  cases eq
  obtain ⟨raw,rawEval,_,decode⟩ := allocation_slots t
  obtain ⟨vs,run,perm⟩ := filled_permutation valid rawEval
  rw [filled,flat,eval.eq_8,roster,field_now read,E.empty,eval.eq_1] at run
  have all : ∀ ys, V.many .seq slotT vs = .many .seq slotT ys →
      ∀ q ∈ ys, ∃ slot, readSlot q = .ok slot := by
    intro ys eq q mem
    cases eq
    obtain ⟨s,_,hs⟩ := decode_mem decode (perm.mem_iff.mp mem)
    exact ⟨s,hs⟩
  obtain ⟨out,pairs,n,eq,keys,placed,track⟩ := trace (r := r) (raw := raw) (zs := []) good run all
  cases eq
  have same := perm.map decodeSlot
  rw [decoded_slots decode] at same
  exact ⟨raw,pairs,n,rawEval,decode,keys,placed.trans (same.append_right _),track⟩


private theorem align {xs ys : List String} {pairs : List (String × Slot)} (order : xs.Perm ys)
    (h : pairs.map Prod.fst = xs) :
    ∃ ps : List (String × Slot), ps.Perm pairs ∧ ps.map Prod.fst = ys := by
  induction order generalizing pairs with
  | nil => exact ⟨pairs,List.Perm.refl _,h⟩
  | cons k _ ih =>
    cases pairs with
    | nil => contradiction
    | cons head tail =>
      obtain ⟨first,rest⟩ := List.cons.inj h
      obtain ⟨ps,perm,keys⟩ := ih rest
      exact ⟨head :: ps,perm.cons _,by rw [List.map_cons,first,keys]⟩
  | swap a b tail =>
    match pairs with
    | [] | [_] => simp at h
    | i :: j :: rest =>
      obtain ⟨hi,hj,hr⟩ := (show i.1 = b ∧ j.1 = a ∧ rest.map Prod.fst = tail by simpa using h)
      exact ⟨j :: i :: rest,List.Perm.swap _ _ _,by simp [hi,hj,hr]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨ps,p1,k1⟩ := ih1 h
    obtain ⟨qs,p2,k2⟩ := ih2 k1
    exact ⟨qs,p2.trans p1,k2⟩

def Allocated (r : Row) (cards : List V) (names : List String) (p : Plan) (ss : List Slot) : Prop :=
  ∃ raw, eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw) ∧
    raw.mapM readSlot = .ok p.slots ∧
    Tracks r raw cards ((CastingPlan.ordinary names).zip ss) ∧
    (CastingPlan.ordinary names).length = ss.length

/-- 对原制作名单的任意重排，得到普通卡一一对应的带来源槽（空位补平民）。
    保留逐卡求值证据；即使制作名单原顺序不同也不会丢失复制目标。 -/
theorem ordinary_assignment {m p names} (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm names) :
    p.slots.length ≤ (CastingPlan.ordinary names).length ∧
    ∃ ss, ss.Perm (padded names p) ∧ Allocated r cards names p ss := by
  obtain ⟨y,x,b,a,z,rs,ids,given,ss,h,t,rfl⟩ := plan
  have view : (validView r).now.lookup "roster" = some (.many .seq castT cards) :=
    (visible_lookup (σ := Casting.schema) (pt := 0) (w := .now) (k := "roster")
      (t := seqT castT) rfl r).trans read
  obtain ⟨raw,pairs,n,ev,decode,keys,perm,track⟩ := traced valid view t.slotTable
  obtain ⟨ps,align,keys'⟩ := align (order.filter standard) keys
  have sort := (align.map Prod.snd).trans perm
  change ps.map Prod.fst = CastingPlan.ordinary names at keys'
  have len := congrArg List.length keys'
  have total := sort.length_eq
  simp only [List.length_map,List.length_append,List.length_replicate] at total len
  change ss.length ≤ _ ∧ _
  refine ⟨by omega,ps.map Prod.snd,?_,raw,ev,decode,?_,by rw [List.length_map]; omega⟩
  · change (ps.map Prod.snd).Perm
      (ss ++ List.replicate ((CastingPlan.ordinary names).length - ss.length) civilian)
    rw [show (CastingPlan.ordinary names).length - ss.length = n by omega]
    exact sort
  · rw [← keys',← List.unzip_fst,← List.unzip_snd,List.zip_unzip]
    intro q mem
    exact track q (align.mem_iff.mp mem)


end Inverse.RecoverPlan
