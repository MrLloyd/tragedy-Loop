import Protagonist.ModuleUseForced

/-! 从真正 G7.无视 调用回推两项授权。相同制作和相同人名的当前身份取自正式求值。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


def Implications (c : Scope) (a k : String) (p : Panel) (value : V) : Prop :=
  ∃ yes force puppet, value = .pair yes (.pair force puppet) ∧
    (yes = .b true → (c.ignores p a k).1 = true) ∧
    (puppet = .b true → (c.ignores p a k).2.2 = true)

theorem flag_table (b : Board seed g d r p snap)
    (mode : snap.now.lookup "m" = some (.key "模组" seed.m))
    (valid : a ∈ characterNames) (seen : Real.host a ∈ g.names)
    (run : eval Plot.giftLib snap [("持卡",V.key "卡" a)] (immunity actorExpr) = .ok raw) :
    let c := exactScope seed g d
    Implications c a (c.current p a (Real.slot g d a)) p raw := by
  have name : eval Plot.giftLib snap [("持卡",V.key "卡" a)] actorExpr = .ok (.key "卡" a) := by
    rw [actorExpr,v,eval.eq_2];rfl
  rw [immunity,eval.eq_7,b.current seen valid name] at run
  change eval _ _ _ (.bind _ _ _) = _ at run
  rw [eval.eq_7] at run
  obtain ⟨flags,scan,rest⟩ := ok_bind run
  have tagged := flags_of (title:=(exactScope seed g d).current p a (Real.slot g d a))
    mode (by rw [List.lookup_cons,beq_self_eq_true]) scan
  obtain ⟨yes,_,left,right,rfl⟩ := Agree.pair_run rest
  obtain ⟨force,puppet,_,last,rfl⟩ := Agree.pair_run right
  refine ⟨_,_,_,rfl,?_,?_⟩
  · rintro rfl
    exact allowed_flag b valid tagged left
  · rintro rfl
    exact puppet_flag b valid tagged last

def FlagLink (lib : Library) :=
  locate Plot.immunitySite.key lib = some (Plot.immunitySite,Plot.giftLib)

theorem mode_at (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s) :
    (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" seed.m) := by
  have f := Real.fields_at dec init pre
  have view : Rule.Progress.view 6 s = Source.view (snapshot s) :=
    Event.Evidence.same_view (by unfold Event.Evidence.Registered;decide +kernel)
      (by unfold Event.Evidence.Registered;decide +kernel) _
  rw [view] at f
  exact f.mode

theorem flag_call (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s)
    (b : Board seed g d s.now p (Source.view (snapshot s))) (link : FlagLink lib)
    (seen : Real.host a ∈ g.names) {term}
    (input : eval lib (Source.view (snapshot s)) env term = .ok (.key "卡" a))
    (run : eval lib (Source.view (snapshot s)) env (.call "G7.无视" term) = .ok raw) :
    let c := exactScope seed g d
    Implications c a (c.current p a (Real.slot g d a)) p raw := by
  obtain ⟨_,arg,body⟩ := Event.Bound.call_result (show locate Plot.immunitySite.key lib =
    some (Plot.immunitySite,Plot.giftLib) from link) run
  rw [input] at arg;cases arg
  exact flag_table b (mode_at dec init pre) (Real.listed dec init seen) seen body

end Joint.ModuleSupport.Notice.Use
