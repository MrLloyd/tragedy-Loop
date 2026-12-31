import Protagonist.ModuleUseUntouched
import Protagonist.ModulePlacedNative

/-! 忍者可照实或从 F2 真实制作身份 f₀ 中替名，须同时排除平民。 -/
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


def Alternate (c : Scope) (k : String) :=
  k = "忍者" ∨ (k ≠ "平民" ∧
    c.names.any (fun x => (c.options x).any fun r => (c.initial x r).front == k) = true)

def InitialLink (lib : Library) := locate "F2.f₀" lib = locate "F2.f₀" (RoleMap.table true)

theorem f0_at (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s) (link : InitialLink lib) :
    eval lib (Source.view (snapshot s)) env roles =
      .ok (.many .seq ordT (d.ns.map (initialRow seed g d))) := by
  have f := Real.fields_at dec init pre
  have view : Rule.Progress.view 6 s = Source.view (snapshot s) :=
    Event.Evidence.same_view (by unfold Event.Evidence.Registered;decide +kernel) (by unfold Event.Evidence.Registered;decide +kernel) _
  rw [view] at f
  have table := Real.Fields.f0 (Real.cast dec init) f true env
  unfold InitialLink at link
  rw [roles,eval.eq_9,link,E.b,eval.eq_1]
  rw [roles,eval.eq_9,E.b,eval.eq_1] at table
  exact table

theorem alternate_at (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s) (link : InitialLink lib)
    (evals : eval lib (Source.view (snapshot s)) env ninjaNames = .ok raw)
    (mem : Has (.key "身份" k) raw) : Alternate (exactScope seed g d) k := by
  rcases Agree.from_cat evals mem with ⟨_,one,_,_,_,e,here⟩|⟨_,menu,inMenu⟩
  · rw [E.one,role,E.key,eval.eq_4,eval.eq_1] at one
    cases one; cases e
    exact .inl (V.key.inj (List.mem_singleton.mp here)).2
  obtain ⟨_,kept,chosen⟩ := Real.from_unique menu inMenu
  obtain ⟨_,earlier,col,elem,non⟩ := Agree.kept kept chosen
  have plain : k ≠ "平民" := by
    intro e; subst k
    have impossible : eval lib (Source.view (snapshot s)) (("替名",V.key "身份" "平民")::
        ("累计." ++ "替名",earlier)::env) (no ((klist "身份" ["平民","忍者"]).has (v "替名"))) = .ok (.b false) := by
      rw [no,E.has,eval.eq_4,eval.eq_5,klist,eval.eq_1,v,eval.eq_2]
      simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,need]
    rw [impossible] at non; cases non
  obtain ⟨_,row,prior,_,source,listed,one,_,_,_,e,here⟩ := Ledger.Power.flat_member col elem
  rw [f0_at dec init pre link] at source
  cases source
  obtain ⟨_,_,_,eq,yes⟩ := listed
  cases eq
  obtain ⟨a,hit,rfl⟩ := List.mem_map.mp yes
  have assigned := (CastWire.reordered dec).subset hit
  have named : Real.host a ∈ g.names := by
    have ne : a ≠ "临时工？" := fun e => (Real.cast dec init).hidden (e ▸ assigned)
    simpa [Real.host,ne] using assigned
  rw [E.one,E.first,E.second,eval.eq_4,eval.eq_4,eval.eq_4,v,eval.eq_2] at one
  cases one; cases e
  refine .inr ⟨plain,List.any_eq_true.mpr ⟨a,assigned,?_⟩⟩
  rw [Origins.slot_one (Real.cast dec init) named]
  exact List.any_eq_true.mpr ⟨_,List.mem_singleton_self _,beq_iff_eq.mpr
    (V.key.inj (List.mem_singleton.mp here).symm).2⟩

end Joint.ModuleSupport.Notice.Use
