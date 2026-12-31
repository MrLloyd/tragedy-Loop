import Protagonist.ModuleRoundAttach
import Protagonist.ModuleEndKnown

/-! HSA 读制作持有者，不读取本轮当前身份。候场、手下、转校生与神灵
    复用 G9 初区复原证明，按同一轮的实际制作行同步。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}

variable {aKey zone person : String} {tableRow actor : V}


def holderArg := (Casting.v "咒术人").first
def candidateRows := Casting.keep "初卡" roster castT ((Casting.v "初卡").first.eq holderArg)
abbrev stageView (s : State) := Rule.Source.view (snapshot s)

theorem holder_rows (h : Fields snap z g d) (distinct : d.ns.Nodup) (mem : person ∈ d.ns)
    (detail : V) (ctx : Row) :
    eval lib snap (("咒术人",V.pair (.key "卡" person) detail)::ctx) candidateRows =
      .ok (.many .seq castT [CastStage.card g (d.given g) person]) := by
  have eq : [CastStage.card g (d.given g) person] =
      (d.ns.filter (· == person)).map (CastStage.card g (d.given g)) := by
    rw [InitialZone.unique_row distinct mem];rfl
  rw [eq]
  refine keep_eval (xs:=d.ns) (pack:=CastStage.card g (d.given g))
    (f:=fun a => a == person) (by decide) (field_now h.roster) ?_ ?_
  · intro x _ prev
    rw [iter]
    apply cmp (kind:="卡")
    · rw [E.first,eval.eq_4,Casting.v,eval.eq_2];rfl
    · rw [holderArg,E.first,eval.eq_4,Casting.v,eval.eq_2];rfl
  · intro x _
    unfold CastStage.card
    cases (d.given g).lookup x with
    | none => split <;> cases g.roster.board.lookup x <;> rfl
    | some v => obtain ⟨_,back,_⟩ := v; cases back <;> split <;> cases g.roster.board.lookup x <;> rfl

theorem holder_origin (data : Fields snap z g d) (distinct : d.ns.Nodup) (mem : person ∈ d.ns)
    (hidden : person ≠ "临时工？") (hand : snap.now.lookup "henchman" = s.now.lookup "henchman")
    (place : InitialZone.Chosen g s person zone) (row : V) (ctx : Row) :
    eval lib snap (("咒术人",V.pair (.key "卡" person) row)::ctx) (Round.atStart holderArg) =
      .ok (.key "区域" zone) := by
  have read := holder_rows (lib:=lib) data distinct mem row ctx
  unfold candidateRows at read
  unfold InitialZone.Chosen at place
  split at place
  · rename_i eq
    subst person
    simp [Round.atStart,holderArg,Casting.get,Casting.card,area,E.key,E.first,E.eq,Casting.v,eval.eq_6,eval.eq_5,
      eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,field_now (hand.trans place),need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  · rename_i other
    rw [Round.atStart]
    simp only [eval.eq_6,Casting.get,eval.eq_5,eval.eq_8,read]
    simp [holderArg,CastStage.card,Casting.card,area,E.key,E.first,E.second,E.eq,Casting.v,castOrigin,eval.eq_6,
      eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,Unary.apply,hidden,other,place]

theorem stage_fields (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root s) : Fields (stageView s) z g d := by
  have eq : stageView s = Progress.view 6 s := same_view
    (by unfold Registered;decide +kernel) (by unfold Registered;decide +kernel) _
  rw [eq];exact fields_at dec init reach

theorem stage_roles (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root s) (ctx : Row) :
    eval program.library (stageView s) ctx roles =
      .ok (.many .seq ordT (d.ns.map (initialRow z g d))) := by
  have table := Real.Fields.f0 (Real.cast dec init) (stage_fields dec init reach) true ctx
  have link : locate "F2.f₀" program.library = locate "F2.f₀" (Ledger.RoleMap.table true) := rfl
  rw [roles,eval.eq_9,link,E.b,eval.eq_1]
  rw [roles,eval.eq_9,E.b,eval.eq_1] at table
  exact table


def resident (face : String) := anyOf "咒术人" roles
  (both ((Casting.v "咒术人").second.eq (single (role face)))
    ((atStart holderArg).eq (Casting.v "初版图")))

def hasHost (c : Context) (p : Scope) (cycle : Nat) (zone face : String) : Prop :=
  ∃ a ∈ p.names, (c.initialArea cycle a).all (· == zone) = true ∧
    ∃ x, p.read a "0" = some x ∧ (p.initial a x).front = face ∧ (p.initial a x).back = none

theorem is_host {face : String} {input : Slot} {ctx : Row}
    (test : eval lib snap
      (("咒术人",V.pair (.key "卡" person) (Real.pair input))::ctx)
      ((Casting.v "咒术人").second.eq (single (role face))) = .ok (.b true)) :
    input.front = face ∧ input.back = none := by
  obtain ⟨_,left,right⟩ := equal_values test
  rw [E.second,eval.eq_4,Casting.v,eval.eq_2] at left
  rw [single,E.pair,eval.eq_5,role,E.key,eval.eq_1,eval.eq_1] at right
  cases left
  have eq : Real.pair input = V.pair (.key "身份" face) (.null roleT) := (Except.ok.inj right).symm
  cases b : input.back <;> simp [Real.pair,b] at eq
  exact ⟨eq,rfl⟩

theorem original_holder {face : String} {u₀ : V} (dec : Decoded z g cap i d)
    (init : Start q (d.json z g) root) (prev : Reach program root s)
    (whereAt : s.pc = pcAt "轮初任意") (seat : v.seat ∈ who)
    (rest : Reach program s t) (other : q.header.m ≠ "FS")
    (run : eval program.library (stageView s) (("初版图",V.key "区域" zone)::
      ("累计." ++ "初版图",u₀)::env) (resident face) = .ok (.b true)) :
    hasHost (observed t q v) (exactScope z g d) (loopN s) zone face := by
  obtain ⟨_,_,_,_,rolesRead,mem,yes⟩ := any_witness run
  rw [stage_roles dec init prev] at rolesRead
  cases rolesRead
  obtain ⟨person,named,rfl⟩ := List.mem_map.mp mem
  have listed := (CastWire.reordered dec).subset named
  have cast := Real.cast dec init
  have hidden : person ≠ "临时工？" := fun eq => cast.hidden (eq ▸ listed)
  obtain ⟨role,area⟩ := checked_both yes
  have actual := is_host role
  obtain ⟨start,_,_,_,_,_,h⟩ := during init.1 (intact_origin dec init) seat prev whereAt (by decide)
  obtain ⟨area0,_,chosen⟩ := InitialZone.chosen dec init h.prev h.beginAt named
  have hand : (stageView s).now.lookup "henchman" = start.now.lookup "henchman" :=
    (visible_lookup (by rfl) _).trans (InitialZone.hand_unchanged h init)
  have nd := CastWire.distinct_names cast.legal
  obtain ⟨_,value,checked⟩ := equal_values area
  rw [Casting.v,eval.eq_2] at checked;cases checked
  have eq := holder_origin (lib:=program.library) (stage_fields dec init prev) nd named hidden hand chosen
  unfold initialRow at value
  change eval _ _ _ (atStart holderArg) = _ at value
  rw [eq] at value
  cases value
  refine ⟨person,listed,?_,_,cast.read (by simpa [Real.host,hidden] using listed),actual⟩
  cases known : (observed t q v).initialArea (loopN s) person with
  | none => rfl
  | some p =>
    have same := InitialZone.locate_initial h dec init seat rest other named known
    rw [InitialZone.found,InitialZone.hand_unchanged h init] at same
    have zoneEq : p = zone := same.symm.trans (InitialZone.assigned chosen)
    simp [zoneEq]

end Joint.ModuleSupport.Delta.StartRound
