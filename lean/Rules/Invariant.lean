import Rules.FinaleReach
import Rules.EventEffects
import Space.SafetyExact

/-! F8 的投影只读取行、结构化控制与已追加的事件。不调用求值、域生成或后继。 -/
namespace Rule.Invariant
open Machine Space.Cost Space.Safety

def items (r : Row) (k : String) :=
  match r.lookup k with
  | some (.many _ _ xs) => xs
  | _ => []
def nat (r : Row) (k : String) :=
  match r.lookup k with
  | some (.n n) => n
  | _ => 0
def key (a : V) := match a with | .pair x _ => x | x => x
def val (a : V) := match a with | .pair _ x => x | x => x
def uniqueKeys (xs : List V) := (xs.map key).Nodup
def names (r : Row) := (items r "roster").map key
def entities (r : Row) :=
  if V.key "卡" "临时工" ∈ names r then V.key "卡" "临时工？" :: names r else names r
def entityPlaces (r : Row) := (entities r).filterMap fun
  | .key _ a => some (V.key "位置" a)
  | _ => none
def boards := Deal.boardNames.map (V.key "位置")
def located (r : Row) := (items r "loc").map key
def destination (r : Row) (a : V) := ∃ z, z ∈ ("远方" :: "移除" :: Deal.boardNames) ∧
  V.pair a (.key "区域" z) ∈ items r "loc"

structure Position (r : Row) : Prop where
  single : uniqueKeys (items r "loc")
  inScope : ∀ a ∈ located r, a ∈ entities r ∧ destination r a
  gone : ∀ a ∈ items r "dead", a ∈ located r
  noCopy : (items r "dead").Nodup
  roles : uniqueKeys (items r "roleMap") ∧ ∀ a ∈ entities r, a ∈ (items r "roleMap").map key

def guards (r : Row) := (items r "tokens").foldl (fun n row => match row with
  | .pair (.pair _ (.key _ "护")) (.n k) => n + k
  | _ => n) 0
structure Stock (r : Row) : Prop where
  single : uniqueKeys (items r "tokens")
  typed : ∀ e ∈ items r "tokens", ∃ a k n, e = .pair (.pair a (.key "种类" k)) (.n n) ∧
    k ∈ ["友","不安","密","护","希","绝"] ∧ 0 < n ∧
    (a ∈ entityPlaces r ∨ (a ∈ boards ∧ k = "密" ∧ n ≤ 3))
  sharedGuard : guards r ≤ 1

def occupied (owner : V) (r : Row) := (items r "zones").filterMap fun
  | .pair (.pair i _) (.pair _ (.just t)) => if (i == V.key "席" "J") == (owner == V.key "席" "J")
    then some t else none
  | _ => none
def hand (r : Row) (owner : V) := (items r "zones").filterMap fun
  | .pair (.pair i u) (.pair (.key _ "手中") _) => if i == owner then some u else none
  | _ => none
def playWitness (r : Row) (u t : V) := ∃ xs,
  V.pair u (.many .seq Deal.placeT xs) ∈ items r "placedAt" ∧ t ∈ xs
def seats := ["J","0","1","2"].map (V.key "席")
def cardKind (r : Row) (i : V) (k : String) (n : Nat) :=
  let side := if i = V.key "席" "J" then "J" else "H"
  ∃ limit b group, V.pair (.key "阵营" side) (.pair (.key "牌" k)
    (.pair (.n limit) (.pair (.b b) (.key "牌组" group)))) ∈
      (match Constants.actions with | .many _ _ xs => xs | _ => []) ∧
    (group = "授予" ∨ n ≤ limit) ∧ (group = "AHR" → r.lookup "m" = some (.key "模组" "AHR"))
structure DealState (r : Row) : Prop where
  single : uniqueKeys (items r "zones") ∧ uniqueKeys (items r "placedAt")
  exclusive : ∀ i ∈ seats, (occupied i r).Nodup
  domains : ∀ e ∈ items r "zones", ∃ i k n w, key e = .pair i (.pair (.key "牌" k) (.n n)) ∧
    i ∈ seats ∧ n > 0 ∧ cardKind r i k n ∧
    ((w ∈ ["手中","库存","已用","除外"] ∧ val e = .pair (.key "牌区" w) (.null Deal.placeT)) ∨
     (w ∈ ["暗置","明置"] ∧ ∃ t, val e = .pair (.key "牌区" w) (.just t) ∧ playWitness r (key e) t))

def Clock (r : Row) := 1 ≤ nat r "loop" ∧ nat r "loop" ≤ nat r "loops" ∧
  nat r "day" ≤ nat r "days" ∧ (nat r "day" = 0 →
    nat r "loop" = 1 ∧ (r.lookup "phase" = some (.key "文本" "开局") ∨
    r.lookup "phase" = some (.key "文本" "商议") ∨ r.lookup "phase" = some (.key "文本" "决战准备") ∨
    r.lookup "phase" = some (.key "文本" "答题") ∨ r.lookup "phase" = some (.key "文本" "终局")))
def Letters (r : Row) := items r "letters" = [] ∨
  (r.lookup "m" = some (.key "模组" "LL") ∧ (items r "letters").Perm (["A","B","C"].map (V.key "文本")))
def frames : Control.Work → List Control.Frame
  | .run f => [f]
  | .resume ok cut => [ok,cut]
  | .together f fs => f::fs
def CursorValid (p : Program) (s : State) : Prop :=
  match s.pc with
  | .finish w ws => s.now.lookup "phase" = some (V.key "文本" "终局") ∧
      (items s.now "winners" ≠ [] → items s.now "winners" = ((w::ws).map (V.key "席")))
  | .live item tail => s.now.lookup "phase" ≠ some (V.key "文本" "终局") ∧
      ∀ work ∈ item::tail, ∀ f ∈ frames work,
        f.address ∈ p.nodes.map Node.key

def PriorOnly (s : State) := ∀ i ev, s.log[i]? = some ev →
  nat ev.after "eventStart" ≤ i ∧ (items ev.after "used").Nodup

def StageBounds (r : Row) :=
  ∀ track ∈ items r "eventTracks", ∀ ss, track = V.many .seq Event.stageT ss →
    ∀ stage ∈ ss, (∃ key title limit i, (key,title,limit) ∈ Event.catalogue ∧ i < limit ∧
      stage = V.pair (.key "事件" key) (.n i)) ∨ stage = V.pair (.key "事件" "") (.n 0)

def Inactive (r : Row) :=
  (r.lookup "m" ≠ some (.key "模组" "LL") → items r "letters" = [] ∧
    items r "死亡" = [] ∧ items r "沟通" = []) ∧
  (r.lookup "m" ∉ (["AHR","MC","WM"].map fun a => some (V.key "模组" a)) →
    r.lookup "meter" = some (.null .nat))

structure Inv (p : Program) (s : State) : Prop where
  layout : Complete p.schema (snapshot s)
  inactive : Inactive s.now
  segments : StageBounds s.now
  position : Position s.now
  stock : Stock s.now
  deal : DealState s.now
  clock : Clock s.now
  letters : Letters s.now
  cursor : CursorValid p s
  references : PriorOnly s
  once : (items s.now "used").Nodup

def leader (r : Row) (offset : Nat) :=
  match r.lookup "leader" with
  | some (.just (.key _ i)) => V.key "席" (toString ((i.toNat?.getD 0 + offset) % 3))
  | _ => V.key "席" ""

def playing (s : State) (i : V) (budget : Nat) :=
  budget ≤ (hand s.now i).length ∧ (hand s.now i).Nodup ∧
    (occupied i s.now).length + budget ≤ boards.length
def Reserves (s : State) :=
  (s.pc = pcAt "后手放置" → playing s (.key "席" "J")
    (if V.n (nat s.now "day") ∈ items s.now "keyDays" then 1 else 3)) ∧
  ∀ i : Nat, i < 3 → s.pc = pcAt ("放置" ++ toString i) → playing s (leader s.now i) 1

def Pending (s : State) :=
  let r := s.now
  (items r "sources").Nodup ∧
  (∀ a b c, V.pair a b ∈ items r "moves" → V.pair a c ∈ items r "moves" → b = c) ∧
  (∀ e ∈ items r "deathRequests", key e ∈ items r "sources" ∨ key e = V.n (nat r "serial"))
def Tail (s : State) :=
  (s.pc = pcAt "答题" → items s.now "eligible" ≠ []) ∧
  (s.pc = pcAt "判定" → ∃ a, s.now.lookup "answer" = some (.just a)) ∧
  (s.pc = pcAt "整组推理" → (items s.now "letters").length = 3)

/-- 首项与每条后继的输入形状是可剥离的图路径。无可达或求值成功前提。 -/
structure H (p : Program) (s : State) : Prop extends Inv p s where
  tape : Tape (graph p) (pcAt "首队长") s.log s.pc
  resources : Reserves s
  pending : Pending s
  tail : Tail s

theorem full_projection {p s} (h : H p s) : Inv p s := h.toInv

theorem placement_not_empty {p s} (h : H p s) (atPlace : s.pc = pcAt "后手放置") :
    hand s.now (.key "席" "J") ≠ [] := by
  intro emptyHand
  have bound := (h.resources.1 atPlace).1
  rw [emptyHand] at bound
  split at bound <;> contradiction

theorem no_missing_exit {p s address} (h : H p s) (here : s.pc = pcAt address) :
    address ∈ p.nodes.map Node.key := by
  have valid := h.cursor
  rw [CursorValid,here] at valid
  exact valid.2 _ (List.mem_cons_self ..) _ (List.mem_cons_self ..)

theorem typed_tape {p extra config first s}
    (init : Flow.beginGame p extra config = .ok first)
    (full : Complete p.schema (snapshot first)) (reach : Reach p first s) :
    Complete p.schema (snapshot s) ∧ Tape (graph p) (pcAt "首队长") s.log s.pc :=
  ⟨reach_complete full reach,Finale.control_prefix init reach⟩
end Rule.Invariant

