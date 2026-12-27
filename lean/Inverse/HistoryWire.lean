import Inverse.Cutoff
import Inverse.Opening

/-! 从实际投影到首盘读取，见 docs/inverse/shared-checks.md。
    只将标准库文本编解码的消息列保真性单列为前提。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine Rule.Space.Cost

namespace Wire

abbrev Messages := List Observation.Message
abbrev Column := Json × Messages

def pack (x : Column) :=
  Json.mkObj [("initial",x.1),("messages",toJson x.2)]

def envelope (a : Audience) (vs : List Column) : Json :=
  if a == .team then Json.arr (vs.map pack).toArray else (vs.map pack).headD .null

def unpack (a : Audience) (j : Json) : Result (List Json) :=
  if a == .team then do pure (← j.getArr?).toList else pure [j]

/-- 仅对实际编码形状要求组装后读回消息列。无游戏谓词。 -/
def Preserves (a : Audience) (h : String) : Prop :=
  ∀ (vs : List Column) j views, vs.length = a.seats.length →
    (envelope a vs).compress = h → Json.parse h = .ok j → unpack a j = .ok views →
    views.map (·.getObjValD "messages") = vs.map (fun v => toJson v.2)

theorem list_roundtrip {α : Type} [ToJson α] [FromJson α]
    (one : ∀ x : α, fromJson? (toJson x) = .ok x) (xs : List α) :
    fromJson? (toJson xs) = .ok xs := by
  have arr : (xs.map toJson).mapM (fromJson? (α := α)) = .ok xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.mapM_cons,one,ih]
      rfl
  change (Array.mapM (fromJson? (α := α)) (xs.toArray.map toJson)).map Array.toList = _
  rw [List.map_toArray,List.mapM_toArray,arr]
  change Except.ok xs.toArray.toList = _
  rw [List.toList_toArray]

theorem messages_roundtrip (ms : Messages) : fromJson? (toJson ms) = .ok ms := by
  apply list_roundtrip _ ms
  rintro ⟨k,xs⟩
  change (do
    let y ← (fromJson? (α := List String) (toJson xs)).map ULift.up.{0,0}
    pure (k,y.down)) = Except.ok (k,xs)
  rw [list_roundtrip (fun (_ : String) => rfl)]
  rfl

private theorem after_views {a : Audience} {j : Json} {α : Type} {r : α}
    {k : List Json → Result α}
    (ev : (if a == .team then do
             let arr ← j.getArr?
             let v ← pure arr.toList
             k v
           else do
             let v ← pure [j]
             k v) = .ok r) :
    ∃ vs, unpack a j = .ok vs ∧ k vs = .ok r := by
  by_cases ht : (a == .team) = true
  · rw [if_pos ht] at ev
    obtain ⟨arr,harr,ev⟩ := ok_bind ev
    exact ⟨arr.toList,by rw [unpack,if_pos ht,harr]; rfl,ev⟩
  · rw [if_neg ht] at ev
    exact ⟨[j],by rw [unpack,if_neg ht]; rfl,ev⟩

theorem read_fields {a h b} (input : board a h = .ok b) :
    ∃ j v vs ms init, Json.parse h = .ok j ∧ unpack a j = .ok (v :: vs) ∧
      (v :: vs).mapM seatMessages = .ok ms ∧ v.getObjVal? "initial" = .ok init ∧
      init.getObjValAs? String "m" = .ok b.m ∧
      init.getObjValAs? (List Day) "calendar" = .ok b.calendar ∧
      ∃ leader d, init.getObjValAs? (Option Nat) "d" = .ok d ∧
        b.paths = openingPaths a b.m leader d b.places ms := by
  unfold board at input
  cases ev : parseBoard a h with
  | error => rw [ev] at input; contradiction
  | ok r =>
    rw [ev] at input
    cases input
    unfold parseBoard at ev
    obtain ⟨j,hj,ev⟩ := ok_bind ev
    obtain ⟨views,hu,ev⟩ := after_views (a := a) (j := j) ev
    cases views with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨init,hi,ev⟩ := ok_bind ev
      obtain ⟨ms,hm,ev⟩ := ok_bind ev
      refine ⟨_,_,_,_,_,hj,hu,hm,hi,?_⟩
      dsimp only at ev
      split at ev <;> try contradiction
      obtain ⟨_,_,ev⟩ := ok_bind ev
      split at ev <;> try contradiction
      split at ev <;> try contradiction
      obtain ⟨m,hmod,ev⟩ := ok_bind ev
      obtain ⟨d,hd,ev⟩ := ok_bind ev
      obtain ⟨_,_,ev⟩ := ok_bind ev
      obtain ⟨_,_,ev⟩ := ok_bind ev
      split at ev <;> try contradiction
      obtain ⟨cal,hcal,ev⟩ := ok_bind ev
      obtain ⟨_,_,ev⟩ := ok_bind ev
      cases ev
      exact ⟨hmod,hcal,_,d,hd,rfl⟩

theorem read_shape {a h b} (input : board a h = .ok b) :
    ∃ j views ms, Json.parse h = .ok j ∧ unpack a j = .ok views ∧
      views.mapM seatMessages = .ok ms := by
  obtain ⟨j,v,vs,ms,_,hj,hu,hm,_⟩ := read_fields input
  exact ⟨_,_,_,hj,hu,hm⟩

private theorem seat_ok {v ms} (ok : seatMessages v = .ok ms) :
    fromJson? (v.getObjValD "messages") = .ok ms ∧ Cutoff.handCheck ms = true := by
  unfold seatMessages at ok
  obtain ⟨xs,hx,ok⟩ := ok_bind ok
  split at ok
  · cases ok; exact ⟨hx,by assumption⟩
  · contradiction

private theorem checked {views : List Json} {out : List Messages}
    (ok : views.mapM seatMessages = .ok out) :
    ∀ v ∈ views, ∃ ms : Messages, fromJson? (v.getObjValD "messages") = .ok ms ∧
      Cutoff.handCheck ms = true := by
  induction views generalizing out with
  | nil => simp
  | cons v vs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨ms,hx,ok⟩ := ok_bind ok
    obtain ⟨_,tail,_⟩ := ok_bind ok
    exact List.forall_mem_cons.mpr ⟨⟨ms,seat_ok hx⟩,ih tail⟩

private theorem written {c t i v}
    (ok : Protocol.view Round.program t c i t.log.length = .ok v) :
    ∃ init, v = pack (init,Cutoff.visible t i) ∧ Protocol.first Round.program t c i = .ok init := by
  unfold Protocol.view at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  split at ok
  · contradiction
  · obtain ⟨_,_,ok⟩ := ok_bind ok
    obtain ⟨ms,hm,ok⟩ := ok_bind ok
    rw [Cutoff.visible_eq] at hm
    cases hm
    obtain ⟨init,hfirst,ok⟩ := ok_bind ok
    cases ok
    exact ⟨init,rfl,hfirst⟩

private theorem normalized {init ms v} (ok : normalizeView (pack (init,ms)) = .ok v) :
    ∃ x : Column, v = pack x ∧ ms.mapM Observation.message = .ok x.2 ∧
      Observation.initial init = .ok x.1 := by
  unfold normalizeView at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  split at ok
  · contradiction
  · obtain ⟨_,_,ok⟩ := ok_bind ok
    obtain ⟨rawInit,hri,ok⟩ := ok_bind ok
    change Except.ok init = _ at hri
    cases hri
    obtain ⟨j,hj,ok⟩ := ok_bind ok
    obtain ⟨raw,hr,ok⟩ := ok_bind ok
    change Except.ok (toJson ms) = _ at hr
    cases hr
    obtain ⟨xs,hx,ok⟩ := ok_bind ok
    rw [messages_roundtrip] at hx
    cases hx
    obtain ⟨ys,hy,ok⟩ := ok_bind ok
    cases ok
    exact ⟨(j,ys),rfl,hy,hj⟩

private theorem write_all {c t is vs ns}
    (write : List.mapM (fun i => Protocol.view Round.program t c i t.log.length) is = .ok vs)
    (norm : vs.mapM normalizeView = .ok ns) :
    ∃ xs : List Column, ns = xs.map pack ∧ xs.length = is.length ∧
      (∀ x ∈ xs, ∃ i j, Protocol.first Round.program t c i = .ok j ∧ Observation.initial j = .ok x.1) ∧
      (is.mapM (fun i => (Cutoff.visible t i).mapM Observation.message) = .ok (xs.map Prod.snd)) ∧
      ∀ i ∈ is, ∃ x ∈ xs, (Cutoff.visible t i).mapM Observation.message = .ok x.2 := by
  induction is generalizing vs ns with
  | nil =>
    cases write
    cases norm
    exact ⟨[],rfl,rfl,by simp,rfl,by simp⟩
  | cons i is ih =>
    rw [List.mapM_cons] at write
    obtain ⟨v,hw,write⟩ := ok_bind write
    obtain ⟨_,tw,write⟩ := ok_bind write
    cases write
    rw [List.mapM_cons] at norm
    obtain ⟨_,hn,norm⟩ := ok_bind norm
    obtain ⟨_,tn,norm⟩ := ok_bind norm
    cases norm
    obtain ⟨j,rfl,hj⟩ := written hw
    obtain ⟨x,rfl,hx,initial⟩ := normalized hn
    obtain ⟨xs,rfl,len,old,order,tail⟩ := ih tw tn
    refine ⟨x::xs,rfl,by simp [len],List.forall_mem_cons.mpr ⟨⟨i,j,hj,initial⟩,old⟩,
      by rw [List.mapM_cons,hx,order]; rfl,List.forall_mem_cons.mpr ⟨⟨x,by simp,hx⟩,?_⟩⟩
    intro k hk
    obtain ⟨y,hy,ey⟩ := tail k hk
    exact ⟨y,List.mem_cons_of_mem _ hy,ey⟩

private theorem length_ok {α β : Type} {f : α → Result β} {xs ys}
    (ok : List.mapM f xs = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons _ _ ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,ok⟩ := ok_bind ok
    obtain ⟨_,hy,ok⟩ := ok_bind ok
    cases ok
    exact congrArg Nat.succ (ih hy)

private theorem grouped {a vs h} (len : List.length vs = a.seats.length)
    (ok : (match vs with
      | [v] => normalizeHistory a v
      | _ => normalizeHistory a (toJson vs)) = .ok h) :
    ∃ ns, vs.mapM normalizeView = .ok ns ∧
      (if a == .team then Json.arr ns.toArray else ns.headD .null).compress = h := by
  by_cases team : a = Audience.team
  · subst a
    have norm : normalizeHistory .team (toJson vs) = .ok h := by
      split at ok
      · cases len
      · exact ok
    unfold normalizeHistory at norm
    obtain ⟨arr,ha,norm⟩ := ok_bind norm
    change Except.ok (vs.toArray.map id) = _ at ha
    rw [Array.map_id] at ha
    cases ha
    split at norm
    · contradiction
    · obtain ⟨_,_,norm⟩ := ok_bind norm
      obtain ⟨xs,hx,norm⟩ := ok_bind norm
      rw [List.mapM_toArray] at hx
      cases he : vs.mapM normalizeView with
      | error => rw [he] at hx; contradiction
      | ok ns =>
        rw [he] at hx
        cases hx
        exact ⟨ns,rfl,Except.ok.inj norm⟩
  · have one : vs.length = 1 := len.trans (by cases a <;> first | rfl | contradiction)
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp one
    have norm : (do return (← normalizeView v).compress) = Except.ok h := by
      cases a <;> first | exact ok | contradiction
    obtain ⟨x,hx,norm⟩ := ok_bind norm
    refine ⟨[x],?_,?_⟩
    · rw [List.mapM_cons,hx]; rfl
    · rw [if_neg (by simpa using team)]
      exact Except.ok.inj norm

theorem columns {a c t h} (ok : observeHistory a c t = .ok h) :
    ∃ xs : List Column, xs.length = a.seats.length ∧ (envelope a xs).compress = h ∧
      (∀ x ∈ xs, ∃ i j, Protocol.first Round.program t c i = .ok j ∧ Observation.initial j = .ok x.1) ∧
      (a.seats.mapM (fun i => (Cutoff.visible t i).mapM Observation.message) = .ok (xs.map Prod.snd)) ∧
      ∀ i ∈ a.seats, ∃ x ∈ xs, (Cutoff.visible t i).mapM Observation.message = .ok x.2 := by
  unfold observeHistory at ok
  obtain ⟨vs,write,ok⟩ := ok_bind ok
  obtain ⟨ns,norm,eq⟩ := grouped (a := a) (length_ok write) ok
  obtain ⟨xs,rfl,len,each⟩ := write_all write norm
  exact ⟨xs,len,eq,each⟩

theorem ends {a h b c t} (input : board a h = .ok b)
    (wire : Preserves a h) (ok : observeHistory a c t = .ok h) : Cutoff.EndsInHands a t := by
  obtain ⟨j,views,ms,hj,hv,read⟩ := read_shape input
  obtain ⟨xs,len,eq,_,_,each⟩ := columns ok
  have same := wire xs j views len eq hj hv
  apply Cutoff.ends_normalized
  intro i hi
  obtain ⟨x,hx,hm⟩ := each i hi
  have mem : toJson x.2 ∈ views.map (·.getObjValD "messages") := by
    rw [same]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨v,mv,he⟩ := List.mem_map.mp mem
  obtain ⟨ys,hy,check⟩ := checked read v mv
  rw [he,messages_roundtrip] at hy
  cases hy
  exact ⟨x.2,hm,check⟩

private theorem read_columns {vs ms} {xs : List Column}
    (read : List.mapM seatMessages vs = .ok ms)
    (same : vs.map (·.getObjValD "messages") = xs.map (fun v => toJson v.2)) :
    ms = xs.map Prod.snd := by
  induction vs generalizing ms xs with
  | nil =>
    cases xs <;> try contradiction
    cases read
    rfl
  | cons v vs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.mapM_cons] at read
      obtain ⟨m,one,read⟩ := ok_bind read
      obtain ⟨_,rest,read⟩ := ok_bind read
      cases read
      obtain ⟨eq,tail⟩ := List.cons.inj same
      change v.getObjValD "messages" = toJson x.2 at eq
      have h := (seat_ok one).1
      rw [eq,messages_roundtrip] at h
      cases h
      rw [List.map_cons,ih rest tail]

/-- 输入路径过滤器实际使用的消息恰按席次排列，初见和消息来自同一历史。 -/
theorem paths {a h b c t} (input : board a h = .ok b)
    (wire : Preserves a h) (ok : observeHistory a c t = .ok h) :
    ∃ leader d ms, b.paths = openingPaths a b.m leader d b.places ms ∧
      a.seats.mapM (fun i => (Cutoff.visible t i).mapM Observation.message) = .ok ms := by
  obtain ⟨j,v,vs,ms,_,hj,hv,read,_,_,_,leader,d,_,paths⟩ := read_fields input
  obtain ⟨xs,len,eq,_,order,_⟩ := columns ok
  have rows := read_columns read (wire xs j _ len eq hj hv)
  exact ⟨leader,d,ms,paths,by rw [rows,order]⟩

end Wire
end Inverse.Opening
