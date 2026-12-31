import Protagonist.ModuleRoundDeal

namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
  {b c : Bool} {zones : V}


def publicLine : V → Bool
  | .pair _ (.pair (.key _ k) _) => k != "手牌"
  | _ => true

def Sent (raw : V) (letters : List Message) :=
  ∃ ty xs, raw = .many .seq ty xs ∧ xs.filter publicLine = letters.map Disclosure.pack

def send (lib : Library) (snap : Snapshot) (zones : V) (b c : Bool) (prev owner : V) :=
  eval lib snap (("持有人",owner)::("已通知",prev)::dealing zones b c)
    (enqueue.cat (.one .seq personal))

theorem sends {prev a ys} (mem : a ∈ ["0","1","2","J"]) (sent : Sent prev ys)
    (run : send lib snap zones b c prev (.key "席" a) = .ok raw) :
    Sent raw (mail b c a ++ ys) := by
  obtain ⟨ty,vs,rfl,pub⟩ := sent
  rw [send,E.cat,eval.eq_5] at run
  obtain ⟨_,read,h⟩ := ok_bind run
  obtain ⟨_,hand,done⟩ := ok_bind h
  rw [E.one,eval.eq_4] at hand
  obtain ⟨_,code,e⟩ := ok_bind hand
  cases e
  obtain ⟨_,_,_,pair,rfl⟩ := Event.Routes.pair_run code
  obtain ⟨_,_,tag,_,rfl⟩ := Event.Routes.pair_run pair
  rw [txt,E.key,eval.eq_1] at tag
  cases tag
  have yes : ((mail b c a).map Disclosure.pack).filter publicLine = (mail b c a).map Disclosure.pack := by
    unfold mail;split <;> rfl
  rcases enqueue_read lib snap zones b c a ty vs mem with one|one
  all_goals
    cases Except.ok.inj (one.symm.trans read)
    cases done
    refine ⟨_,_,rfl,?_⟩
    rw [arrange,List.filter_append,List.filter_append,yes,pub,List.map_append]
    exact List.append_nil _

theorem deliveries {z} (run : eval dealingLib snap (dealing z b c)
    (.fold "持有人" "已通知" deals (.empty .seq Deal.msgT)
      (enqueue.cat (.one .seq personal))) = .ok raw) : Sent raw (newMails b c) := by
  rw [eval.eq_8,deals,klist,eval.eq_1] at run
  simp only [E.empty,eval.eq_1,Bind.bind,Except.bind,List.map_cons,List.map_nil] at run
  change List.foldlM (send dealingLib snap z b c) (.many .seq Deal.msgT [])
    [.key "席" "0",.key "席" "1",.key "席" "2",.key "席" "J"] = .ok raw at run
  rw [List.foldlM_cons] at run
  obtain ⟨_,h0,more⟩ := ok_bind run
  rw [List.foldlM_cons] at more
  obtain ⟨_,h1,more⟩ := ok_bind more
  rw [List.foldlM_cons] at more
  obtain ⟨_,h2,more⟩ := ok_bind more
  rw [List.foldlM_cons] at more
  obtain ⟨_,hj,done⟩ := ok_bind more
  cases done
  have first := sends (by decide) (ys:=[]) ⟨_,_,rfl,rfl⟩ h0
  have one := sends (by decide) first h1
  have two := sends (by decide) one h2
  simpa only [newMails,List.append_assoc,List.append_nil] using sends (by decide) two hj

theorem awards (run : eval program.library snap env (expr "G6.发牌消息") = .ok raw) :
    ∃ b c, eval giftLib snap [("_单位",.b true)] grantConditions = .ok (.pair (.b b) (.b c)) ∧
      Sent raw (newMails b c) := by
  rw [unit_call links.1,dealingMessages,eval.eq_7] at run
  obtain ⟨zones,_,h⟩ := ok_bind run
  rw [eval.eq_7] at h
  obtain ⟨_,read,fold⟩ := ok_bind h
  change eval dealingLib _ _ _ = _ at read
  rw [unit_call links.2] at read
  obtain ⟨_,_,p,n,rfl⟩ := Event.Routes.pair_run read
  obtain ⟨_,rfl⟩ := boolean p
  obtain ⟨_,rfl⟩ := boolean n
  exact ⟨_,_,read,deliveries fold⟩

def publicOnly (m : Message) := m.kind != "手牌"

theorem recovered (ok : Sent raw (newMails b c)) (dec : messages raw = .ok old) :
    old.filter publicOnly = newMails b c := by
  obtain ⟨ty,xs,rfl,eq⟩ := ok
  rw [Disclosure.exact_pack dec] at eq
  have filt : (old.map Disclosure.pack).filter publicLine = (old.filter publicOnly).map Disclosure.pack := by
    clear dec eq
    induction old with
    | nil => rfl
    | cons m ms ih =>
      rw [List.map_cons,List.filter_cons,ih,List.filter_cons]
      change (if publicOnly m then _ else _) = _
      split <;> rfl
  rw [filt] at eq
  refine (List.map_inj_right ?_).mp eq
  rintro ⟨a,k,ns⟩ ⟨a',k',ns'⟩ h
  simp only [Disclosure.pack,V.pair.injEq,V.key.injEq,true_and,V.many.injEq,words] at h
  have same : a = a' := (List.map_inj_right (fun _ _ e => (V.key.inj e).2)).mp h.1
  have args : ns = ns' := (List.map_inj_right (fun _ _ e => (V.key.inj e).2)).mp h.2.2
  rw [same,args,h.2.1]

theorem no_late (eq : old.filter publicOnly = newMails b c) : ∀ m ∈ old,
    m.kind = "手牌" ∨ m.kind = "授予" := by
  intro m h
  by_cases hand : m.kind = "手牌"
  · exact .inl hand
  have sent : m ∈ newMails b c := by
    rw [← eq]
    exact List.mem_filter.mpr ⟨h,bne_iff_ne.mpr hand⟩
  have names : (newMails b c).all (fun k => k.kind == "授予") = true := by
    cases b <;> cases c <;> decide +kernel
  exact .inr (beq_iff_eq.mp (List.all_eq_true.mp names _ sent))

def granted (card : String) (m : Msg) := m.1 == "授予" && m.2[1]? == some card

theorem filtered (a card : String) (old : List Message) :
    (col a old).any (granted card) = (col a (old.filter publicOnly)).any (granted card) := by
  induction old with
  | nil => rfl
  | cons m ms ih =>
    have split : col a (m::ms) = col a [m] ++ col a ms := (col_append _ [m] _)
    rw [split,List.any_append,ih,List.filter_cons]
    split
    · rw [show col a (m :: ms.filter publicOnly) = _ from col_append a [m] (ms.filter publicOnly),List.any_append]
    · rename_i no
      simp [publicOnly] at no
      have off : (col a [m]).any (granted card) = false := by
        simp only [col,project,List.filter_cons,List.filter_nil]
        split
        · change (granted card (canon (m.kind,m.args)) || false) = false
          rw [no];rfl
        rfl
      rw [off,Bool.false_or]

theorem receiver (seat : a ∈ who) (eq : old.filter publicOnly = newMails b c) :
    (col a old).any (granted "希望+1") = b ∧ (col a old).any (granted "绝望+1") = c := by
  rw [filtered,filtered a "绝望+1",eq]
  simp only [who,List.mem_cons,List.not_mem_nil,or_false] at seat
  rcases seat with rfl|rfl|rfl|rfl <;> cases b <;> cases c <;> decide +kernel

end Joint.ModuleSupport.Delta.StartRound
