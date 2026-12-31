import Protagonist.ModuleUseFixed
import Protagonist.ModuleRuleSides
import Protagonist.ModuleDisclosureStays

/-! 203 号的步内盘面只能是该次提交的左、右读面。供其它结算复用。 -/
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


open Delta
variable {v : Joint.View} {after : State}

theorem prior_side (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m) :
    u.prior = Received s v.seat ∨ u.prior = Received after v.seat := by
  have safe := intact_origin dec init
  have clock := received_time init.1 (start_log init) read.prev seat safe
  have either := (step_clock init.1 read.prev read.norm read.lab read.origin seat safe _ clock).2
    (visible s v.seat).length u read.mem
  rw [read.origin.recorded read.execute,Received,Received,visible_record,List.foldl_append]
  exact either

def oppositeScope : V → Bool
  | .pair (.key "模组" m) (.pair (.key "规则" k) _) => k != "AHR.R10" || m == "AHR"
  | _ => true

theorem opposite_only (cast : Cast seed g d) (yes : "AHR.R10" ∈ g.p.x) : seed.m = "AHR" := by
  have all : (Rule.Progress.items Constants.rules).all oppositeScope = true := by decide +kernel
  obtain ⟨_,rule⟩ := (sides_valid cast.legal).other _ yes
  exact beq_iff_eq.mp (show (seed.m == "AHR") = true from List.all_eq_true.mp all _ rule)

def aligned (a : String) (p p' : Panel) (x : List String) :=
  p'.uneasy a = p.uneasy a ∧ ("AHR.R10" ∈ x → ∀ k, p'.count a k = p.count a k)

/-- 对变动人取当前身份时，唯一可能跨越身份阈值的是 AHR.R10 下临时工本人自加。 -/
theorem Dues.read_at {x : List String} (due : Dues p p' key) (valid : a ∈ characterNames)
    (who : key = ("临时工？",1) → a = "临时工？") :
    aligned a p p' x ∨ a = "临时工？" ∧ "AHR.R10" ∈ x ∧
      p'.count "临时工？" "友" = p.count "临时工？" "友" + 2 := by
  rcases due.change with still|⟨key,b,_,plus,other⟩
  · exact .inl ⟨by simp only [Panel.uneasy,still a valid],fun _ => still a valid⟩
  have eq : p'.uneasy a = p.uneasy a := by
    rw [Panel.uneasy,Panel.uneasy,other a valid "绝" (by simp),other a valid "不安" (by simp)]
  by_cases hit : "AHR.R10" ∈ x
  · by_cases self : b = a
    · rw [self,who key] at plus
      exact .inr ⟨who key,hit,plus⟩
    · exact .inl ⟨eq,fun _ k => other a valid k (fun h => self (Prod.mk.inj h).1.symm)⟩
  · exact .inl ⟨eq,fun h => False.elim (hit h)⟩

def screen (seed : Seed) (g : Input) (ctx : Context) (u : Read) (a : String) : Panel :=
  ctx.disclosure seed.m g.p.x u a

theorem selected_side (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "揭示") (nonFS : q.header.m ≠ "FS")
    (shape : old = [Disclosure.reveal m.args] ∨
      ∃ ts, old = [Disclosure.choice ts,Disclosure.reveal m.args])
    (due : Dues (Received s v.seat) (Received after v.seat) key)
    (valid : a ∈ characterNames) (self : key = ("临时工？",1) → a = "临时工？") :
    screen seed g (observed t q v) u a = Received s v.seat ∨
      screen seed g (observed t q v) u a = Received after v.seat ∧
        aligned a (Received s v.seat) (Received after v.seat) g.p.x := by
  by_cases active : "AHR.R10" ∈ g.p.x ∧ a = "临时工？" ∧
      (Received after v.seat).count "临时工？" "友" = (Received s v.seat).count "临时工？" "友" + 2
  · left
    obtain ⟨hit,rfl,gain⟩ := active
    rw [screen,opposite_only (Real.cast dec init) hit]
    exact Disclosure.received read.origin init.1 read.prev read.execute read.next seat read.mem
      kind shape gain nonFS hit
  have here : screen seed g (observed t q v) u a = u.prior := by
    by_cases enabled : "AHR.R10" ∈ g.p.x ∧ a = "临时工？"
    · exact Disclosure.stays read.origin init.1 read.prev read.execute read.next seat read.mem
        kind (fun gain => active ⟨enabled.1,enabled.2,gain⟩) nonFS
    · by_cases hit : "AHR.R10" ∈ g.p.x
      · exact Disclosure.elsewhere (.inr (.inr fun same => enabled ⟨hit,same⟩))
      · exact Disclosure.elsewhere (.inr (.inl hit))
  rw [here]
  rcases prior_side dec init seat read with eq|eq
  · exact .inl eq
  refine .inr ⟨eq,?_⟩
  exact (due.read_at valid self).resolve_right fun h => active ⟨h.2.1,h.1,h.2.2⟩

end Joint.ModuleSupport.Notice.Use
