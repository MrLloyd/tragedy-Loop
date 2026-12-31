import Protagonist.ModuleEventThreshold
import Protagonist.ModuleEndPeople

/-! 单人通过判定的全部实参来自同一合法制作和 301 之前的主盘。
    实位、生者和身份按读点恢复，真题来自 F1，仙人限度来自制作附参。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}

structure TrialView (r : Seed) (g : Input) (d : Digits) (p : Panel)
    (snap : Snapshot) (item : Item) : Prop where
  board : ∃ w, Board r g d w p snap
  names : ListedPanel g p
  valid : ∀ x, host x ∈ g.names → x ∈ characterNames
  actor : ∀ x ∈ item.names, host x ∈ g.names
  mode : snap.now.lookup "m" = some (.key "模组" r.m)
  limit : snap.now.lookup "extra.limit" = some (CastWire.natField d.ex "limit")
  actual : EventAt snap item
  title : ∀ env, eval eligibleLib snap env (Rule.Event.findTitle Rule.Event.actual) =
    .ok (.key "文本" item.actual)
  living : ∀ env, ∃ ys : List String,
    eval eligibleLib snap env live = .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧ ys.Perm p.living

theorem live_trial : Ledger.LiveLink eligibleLib := ⟨_,_,rfl,rfl,rfl⟩

theorem Announcement.trial_view (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) (single : (Item.mk key actor).crowd = false) :
    TrialView r g d e.start.prior (Source.view (snapshot s)) ⟨key,actor⟩ := by
  have b := h.at_board dec init
  have actual := (h.item line).1
  have mode : (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (show grant Round.program.schema 310 .now "m" = some scopeT from rfl) _).trans
      (configured dec init h.pre (k:="m") (by decide))
  refine ⟨⟨_,b⟩,b.sites.listed dec init h.pre,fun _ => listed dec init,
    (actor_names dec init line single).2,mode,?_,actual,
    actual.title linked_incidents mode (actor_domain dec line).1,b.people init h.pre live_trial⟩
  exact (visible_lookup (show grant Round.program.schema 310 .now "extra.limit" = some (.opt .nat) from rfl) _).trans
    (configured dec init h.pre (k:="extra.limit") (by decide))

def nowRole (r : Seed) (g : Input) (d : Digits) (p : Panel) (x : String) :=
  (exactScope r g d).current p x (slot g d x)

theorem cmp {lib lhs rhs kind a b}
    (l : eval lib snap env lhs = .ok (.key kind a))
    (r : eval lib snap env rhs = .ok (.key kind b)) :
    eval lib snap env (lhs.eq rhs) = .ok (.b (a == b)) := by
  rw [E.eq,Death.eval_at_bin _ l r];simp only [Binary.apply,Death.key_test]

theorem in_list {lib src kind name}
    (value : eval lib snap env src = .ok (.key kind name)) (xs : List String) :
    eval lib snap env ((klist kind xs).has src) = .ok (.b (xs.contains name)) := by
  have rows : eval lib snap env (klist kind xs) = .ok (.many .seq (.key kind) (xs.map (V.key kind))) := by
    rw [klist,eval.eq_1];rfl
  rw [E.has,Death.eval_at_bin _ rows value]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem TrialView.role_is (h : TrialView r g d p snap item) {src : E}
    (mem : host x ∈ g.names) (read : eval eligibleLib snap env src = .ok (.key "卡" x))
    (key : String) :
    eval eligibleLib snap env (Rule.Event.roleIs src key) = .ok (.b (nowRole r g d p x == key)) := by
  obtain ⟨_,b⟩ := h.board
  have tag : eval eligibleLib snap env (role key) = .ok (.key "身份" key) := by
    rw [role,E.key,eval.eq_1];rfl
  exact cmp (b.current mem (h.valid x mem) read) tag

theorem trial_have {A : Type} {lib test left right yes}
    {encode : A → V} {a b : A} (check : eval lib snap env test = .ok (.b yes))
    (one : eval lib snap env left = .ok (encode a)) (two : eval lib snap env right = .ok (encode b)) :
    eval lib snap env (.cond test left right) = .ok (encode (if yes then a else b)) := by
  rw [Death.eval_cond check]
  split <;> assumption

end Joint.ModuleSupport.Origin
