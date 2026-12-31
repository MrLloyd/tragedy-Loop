import Protagonist.ModuleEventActors
import Protagonist.ModuleUseNinjaRead

/-! 正式自白的实参、揭示列和公告名来自同一参数行。忍者替名只在
    当事人仍存活且确为忍者时取自同一制作的 f₀ 集合。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Delta.KeyImpact

variable {p : Actor} {part : V}

variable {gate : E} {dest : Exit} {j : Nat} {a seat : String} {result meta x : V}
  {board : Panel}

theorem link_init : Notice.Use.InitialLink confessionLib := by rfl
theorem link_alive : Ledger.LiveLink confessionLib := ⟨_,_,rfl,rfl,rfl⟩

def Player (g : Input) (snap : Snapshot) (j : Nat) (a : String) :=
  host a ∈ g.names ∧ ∀ ⦃env : Row⦄, eval confessionLib snap env Event.slot = .ok (.n j) →
    eval confessionLib snap env Event.actor = .ok (.key "卡" a)

theorem Before.player (h : Before root s t n l env gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (froze : Delta.KeyImpact.Frozen t p)
    (index : j < (Invariant.items (Source.view (snapshot s)).now "eventTracks").length) :
    ∃ a, Player g (Source.view (snapshot s)) j a := by
  rcases paired init dec h.prev with none|⟨_,xs,held,size,listed⟩
  · obtain ⟨_,not,yes,_⟩ := h.confessed init none no_word froze
    exact False.elim (not yes)
  have same : (Source.view (snapshot s)).now.lookup "eventTracks" = s.now.lookup "eventTracks" :=
    visible_lookup tracks_granted _
  have valid : j < xs.length := by
    rw [←size,Width,Invariant.items]
    rw [Invariant.items,same] at index; exact index
  obtain ⟨a,eq,mem⟩ := listed _ (List.getElem_mem valid)
  refine ⟨a,mem,?_⟩
  intro r index
  have seen : (Source.view (snapshot s)).now.lookup "eventActors" = s.now.lookup "eventActors" :=
    visible_lookup (by rfl) _
  have actors : eval confessionLib (Source.view (snapshot s)) r Event.actors =
      .ok (.many .seq cardT xs) := field_now (seen.trans held)
  have absent : eval confessionLib (Source.view (snapshot s)) r cardElse =
      .ok (.key "卡" "") := by rw [cardElse,Casting.card,E.key,eval.eq_1];rfl
  rw [Event.actor,index_exact actors index absent,List.getElem?_eq_getElem valid,eq];rfl

theorem exposure_value {arg : E}
    (used : eval lib snap env (Event.reveal arg).data = .ok x)
    (display : uncover x p) :
    eval lib snap env Event.actor = .ok (.key "卡" p.1) ∧
    eval lib snap env arg = .ok (.key "身份" p.2) := by
  unfold Event.Impact.data at used
  obtain ⟨y,e,path⟩ := evaluate_field (i := 4) (e := Event.one (Event.actor.pair arg)) used rfl
  obtain ⟨a,b,c,d,u,f,rfl,hit⟩ := display
  have eq : u = y := path _ _ rfl _ _ rfl _ _ rfl _ _ rfl _ _ rfl
  subst y
  have value := Rule.Friendly.Evidence.Gift.one_value e hit
  obtain ⟨_,_,left,right,same⟩ := Event.Routes.pair_run value
  cases same
  exact ⟨left,right⟩

theorem current_or_fake (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (pre : Reach Round.program root s)
    (b : Board r g d s.now board (Source.view (snapshot s)))
    (who : Player g (Source.view (snapshot s)) j a)
    (ran : eval confessionLib (Source.view (snapshot s)) (args j) Event.confess = .ok result)
    (selected : Has (.pair meta x) result) (visible : uncover x p) :
    p.1 = a ∧ reveals (exactScope r g d) board a p.2
      ((exactScope r g d).current board a (Real.slot g d a)) = true := by
  have index : eval confessionLib (Source.view (snapshot s)) (args j) Event.slot = .ok (.n j) := by
    rw [Event.slot,v,eval.eq_2];rfl
  have look := who.2 index
  have role := b.current who.1 (Real.listed dec init who.1) look
  rcases Rule.Progress.or_cond ran with ⟨guard,substitute⟩|⟨_,truth⟩
  · obtain ⟨_,_,_,names,rfl,source⟩ := Event.Routes.each_collected substitute
    obtain ⟨sample,hit,prior,effect⟩ := source _ (has_many.mp selected)
    obtain ⟨_,_,_,used,eq⟩ := Event.Routes.pair_run effect
    cases eq
    obtain ⟨actor,name⟩ := exposure_value used visible
    rw [Event.t,v,eval.eq_2] at name
    cases name
    have approved := Notice.Use.alternate_at dec init pre link_init names (has_many.mpr hit)
    have chosen := who.2 (env := ("所选",V.key "身份" p.2)::("累计.所选",prior)::args j)
      (by rw [Event.slot,v,eval.eq_2];rfl)
    have person := (V.key.inj (Except.ok.inj (actor.symm.trans chosen))).2
    rcases Rule.Progress.or_cond guard with ⟨alive,ninja⟩|⟨_,bad⟩
    · obtain ⟨_,same,mem⟩ := Notice.Use.live_reference b init pre link_alive alive
      cases Except.ok.inj (look.symm.trans same)
      obtain ⟨_,read,wanted⟩ := Rule.Progress.equal_values ninja
      rw [Casting.role,E.key,eval.eq_1] at wanted;cases wanted
      have actual := (V.key.inj (Except.ok.inj (role.symm.trans read))).2
      exact ⟨person,Notice.Use.ninja_allowed actual (List.mem_filter.mp mem).2 approved⟩
    · rw [E.b,eval.eq_1] at bad;cases bad
  · have one := Rule.Friendly.Evidence.Gift.one_value truth selected
    obtain ⟨_,_,_,used,same⟩ := Event.Routes.pair_run one
    cases same
    obtain ⟨actor,name⟩ := exposure_value used visible
    refine ⟨(V.key.inj (Except.ok.inj (actor.symm.trans look))).2,?_⟩
    rw [reveals,(V.key.inj (Except.ok.inj (name.symm.trans role))).2,beq_self_eq_true,Bool.true_or]

end Joint.ModuleSupport.Origin.Track
