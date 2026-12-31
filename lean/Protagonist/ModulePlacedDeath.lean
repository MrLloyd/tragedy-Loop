import Protagonist.ModulePlacedEnd
import Protagonist.ModuleNoticeBase

/-! 死时来源按原序和重数解释。密钥与深潜者使用同一死亡批前的身份。 -/
namespace Joint.ModuleSupport.Delta.KeyDeath
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Dusk Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

abbrev Person := String × String × Bool × Bool

def orig (p : Person) : V :=
  .pair (.key "卡" p.1) (.pair (.key "身份" p.2.1) (.pair (.b p.2.2.1) (.b p.2.2.2)))
def key (p : Person) := p.2.1 == "密钥"
def rises (p : Person) := p.2.2.2
def notice (p : Person) : Message := ⟨who,"揭示",[p.1,p.2.1]⟩
def posted (p : Person) := V.pair Constants.seats (.pair (.key "文本" "揭示")
  (.many .seq Casting.textT [.key "文本" p.1,.key "文本" p.2.1]))

variable {s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {xs : List Person}

def People (snap : Snapshot) (xs : List Person) :=
  snap.now.lookup "deathOrigins" = some (.many .seq Death.originT (xs.map orig))

theorem people_at (full : Complete program.schema mid) : ∃ xs, People (Rule.Source.view mid) xs := by
  obtain ⟨_,read,typed⟩ := full.1 "deathOrigins" _ rfl
  obtain ⟨ys,rfl,members⟩ := typed_many typed
  have encode : ∃ xs : List Person, ys = xs.map orig := by
    clear read typed
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons y ys ih =>
      obtain ⟨xs,eq⟩ := ih (fun x m => members _ (List.mem_cons_of_mem _ m))
      obtain ⟨v,b,rfl,t,more⟩ := typed_pair (members y (List.mem_cons_self ..))
      obtain ⟨a,rfl⟩ := typed_key t
      obtain ⟨role,p,rfl,f,flags⟩ := typed_pair more
      obtain ⟨k,rfl⟩ := typed_key f
      obtain ⟨l,r,rfl,x,z⟩ := typed_pair flags
      obtain ⟨u,rfl⟩ := typed_bit x
      obtain ⟨w,rfl⟩ := typed_bit z
      exact ⟨(a,k,u,w)::xs,by rw [eq];rfl⟩
  obtain ⟨xs,rfl⟩ := encode
  exact ⟨xs,(visible_lookup (show grant program.schema 310 .now "deathOrigins" =
    some (.many .seq Death.originT) by decide +kernel) mid.now).trans read⟩

theorem kept (ps : People snap xs) :
    eval lib snap env (deathRole "密钥") =
      .ok (.many .seq Death.originT ((xs.filter key).map orig)) := by
  have eq : (xs.filter key).map orig = xs.flatMap (fun p => if key p then [orig p] else []) := by
    clear ps; induction xs with
    | nil => rfl
    | cons y ys ih => by_cases h : key y <;> simp [h,ih]
  rw [eq]
  apply flat_rows (field_now ps)
  rintro ⟨a,k,b,e⟩ _ prev
  refine ⟨Death.originT,?_⟩
  by_cases h : k = "密钥" <;>
    simp [E.eq,E.one,E.empty,E.first,E.second,role,E.key,v,eval,orig,key,need,List.lookup_cons,h,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] <;> rfl

theorem submerged (ps : People snap xs) :
    eval lib snap env diver = .ok (.many .seq Death.originT ((xs.filter rises).map orig)) := by
  have eq : (xs.filter rises).map orig = xs.flatMap (fun p => if rises p then [orig p] else []) := by
    clear ps; induction xs with
    | nil => rfl
    | cons y ys ih => by_cases h : rises y <;> simp [h,ih]
  rw [eq]
  apply flat_rows (field_now ps)
  rintro ⟨a,k,b,e⟩ _ prev
  refine ⟨Death.originT,?_⟩
  cases e <;> simp [rises,orig,E.one,E.empty,E.second,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,Unary.apply] <;> rfl

theorem ids_map (xs : List Person) : xs.map posted = xs.flatMap (fun x => [posted x]) := by
  induction xs <;> simp_all

def keyMsg := flat "钥" (deathRole "密钥") Deal.msgT
  (Death.announce "揭示" (fields [Deal.text (v "钥").first,txt "密钥"]))

theorem key_msg (ps : People snap xs) :
    eval lib snap env keyMsg = .ok (.many .seq Deal.msgT ((xs.filter key).map posted)) := by
  rw [ids_map]
  apply flat_rows (kept ps)
  rintro ⟨a,k,b,e⟩ h prev
  have eq : k = "密钥" := beq_iff_eq.mp (List.mem_filter.mp h).2
  subst k
  refine ⟨Deal.msgT,?_⟩; simp [Death.announce,Death.everyone,fields,txt,E.key,E.one,E.empty,E.cat,E.pair,E.first,E.second,Deal.text,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,orig,posted,Constants.seats,V.pack,arrange] <;> exact ⟨rfl,rfl⟩

theorem rise_msg (ps : People snap xs) :
    eval lib snap env diverReveal = .ok (.many .seq Deal.msgT ((xs.filter rises).map posted)) := by
  rw [ids_map]
  apply flat_rows (submerged ps)
  intro p _ prev; refine ⟨Deal.msgT,?_⟩; simp [Death.announce,Death.everyone,fields,txt,E.key,E.one,E.empty,E.cat,E.pair,E.first,E.second,Deal.text,v,eval,need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,orig,posted,Constants.seats,V.pack,arrange] <;> exact ⟨rfl,rfl⟩

theorem decode_posted (xs : List Person) :
    messages (.many .seq Deal.msgT (xs.map posted)) = .ok (xs.map notice) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,messages,List.mapM_cons]
    rw [messages] at ih
    rw [ih];rfl

def tail : E :=
  match triggerMessages with
  | .bin _ _ (.bin _ _ z) => z
  | _ => .b false

theorem trigger_shape : triggerMessages = diverReveal.cat (keyMsg.cat tail) := rfl

theorem no_tail {y z}
    (run : eval lib snap env tail = .ok raw)
    (mem : Has (.pair y (.pair (.key "文本" "揭示") z)) raw) : False := by
  have check : Tagged.clean 108 (fun _ => false) false none tail = true := by decide +kernel
  have read := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
    (Tagged.none_acc env) check run
  exact (by decide : Tagged.allowed 108 "揭示" ≠ true) (read _ mem _ _ rfl _ _ rfl)

theorem message_source {m : Message}
    (ps : People snap xs) (run : eval lib snap env triggerMessages = .ok raw)
    (dec : messages raw = .ok old) (mem : m ∈ old) (kind : m.kind = "揭示") :
    ∃ p ∈ xs, m = notice p ∧ (key p = true ∨ rises p = true) := by
  obtain ⟨y,z,hit,audience,args⟩ := Tagged.message dec mem
  rw [kind] at hit
  have back {f : Person → Bool} (flag : f = key ∨ f = rises) (msg : Has (.pair y (.pair (.key "文本" "揭示") z))
      (.many .seq Deal.msgT ((xs.filter f).map posted))) : ∃ p ∈ xs, m = notice p ∧ (key p = true ∨ rises p = true) := by
    obtain ⟨_,_,_,eq,seen⟩ := msg
    cases eq
    obtain ⟨p,member,h⟩ := List.mem_map.mp seen
    simp only [posted,V.pair.injEq,true_and] at h
    rcases h with ⟨rfl,rfl⟩
    have access : m.audience = who := (Except.ok.inj audience).symm
    have names : m.args = [p.1,p.2.1] := (Except.ok.inj args).symm
    refine ⟨p,(List.mem_filter.mp member).1,?_,by rcases flag with rfl|rfl; exact .inl (List.mem_filter.mp member).2;exact .inr (List.mem_filter.mp member).2⟩
    cases m;unfold notice;simp_all only [Message.mk.injEq,true_and]
  rw [trigger_shape] at run
  rcases Agree.from_cat run hit with ⟨_,read,found⟩|⟨_,more,found⟩
  · rw [rise_msg ps] at read;cases read
    exact back (by first | left;rfl | right;rfl) found
  rcases Agree.from_cat more found with ⟨_,read,found⟩|⟨_,read,found⟩
  · rw [key_msg ps] at read;cases read
    exact back (by first | left;rfl | right;rfl) found
  exact False.elim (no_tail read found)

theorem posted_present {p}
    (dec : messages raw = .ok old) (hit : Has (posted p) raw) : notice p ∈ old := by
  obtain ⟨kind,t,rows,rfl,inside⟩ := hit
  cases kind <;> try contradiction
  induction rows generalizing old with
  | nil => contradiction
  | cons x xs ih =>
    rw [messages,List.mapM_cons] at dec
    obtain ⟨m,read,rest⟩ := ok_bind dec
    obtain ⟨ms,more,done⟩ := ok_bind rest
    cases done
    rcases List.mem_cons.mp inside with h|m
    · subst x
      have one : m = notice p := (Except.ok.inj read).symm
      exact List.mem_cons.mpr (.inl one.symm)
    · exact List.mem_cons_of_mem _ (ih m more)

theorem key_notice (auth : a ∈ who) (ps : People snap xs)
    (run : eval lib snap env triggerMessages = .ok raw) (dec : messages raw = .ok old) :
    rawKey a old ↔ ∃ p ∈ xs, key p = true := by
  constructor
  · rintro ⟨m,mem,_,kind,k⟩
    obtain ⟨p,here,rfl,_⟩ := message_source ps run dec mem kind
    exact ⟨p,here,beq_iff_eq.mpr (Option.some.inj k)⟩
  · rintro ⟨p,here,k⟩
    have hit : Has (posted p) raw := by
      rw [trigger_shape] at run
      apply cat_right run
      intro x more
      apply cat_left more
      intro y yes
      rw [key_msg ps] at yes;cases yes
      exact ⟨_,_,_,rfl,List.mem_map_of_mem (List.mem_filter.mpr ⟨here,k⟩)⟩
    exact ⟨_,posted_present dec hit,auth,rfl,congrArg some (beq_iff_eq.mp k)⟩

end Joint.ModuleSupport.Delta.KeyDeath
