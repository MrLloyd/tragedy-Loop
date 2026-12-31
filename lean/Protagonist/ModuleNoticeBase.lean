import Protagonist.ModuleTagPoint
import Protagonist.ModuleOriginsLocal
import Protagonist.ModuleRuleSides
import Protagonist.ModuleCurrent
import Protagonist.ModuleCover

/-! 身份通告沿授权投影定位同一消息。原消息的参数先经正式解码，
    再按权限判定实际可见的席位。预写前后都读取同一份初始制作。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


theorem first_field (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire)
    {key : String} {ty : Ty} (member : key ∈ Casting.layout.map Prod.fst)
    (read : grant Round.program.schema 310 .now key = some ty) :
    (Source.view mid).now.lookup key = (CastWire.expected seed g d).lookup key := by
  obtain ⟨_,_,put⟩ := h.before
  have fixed : allow Round.program.schema n.node.point key = none :=
    Invariant.no_config_write _ _ _ member _
  rw [Source.view,restrict,visible_lookup read,(install_frame put).2.2 _ (.inr fixed)]
  exact configured dec init reach member

theorem row_mode (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire) :
    (Source.view mid).now.lookup "m" = some (.key "模组" seed.m) :=
  first_field (key := "m") (ty := scopeT) dec init reach h (by decide) rfl

theorem row_side (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (h : FromStep s n l ms env mid raw old post wire) :
    (Source.view mid).now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))) :=
  first_field (key := "x") (ty := seqT ruleT) dec init reach h (by decide) rfl

theorem correct_guard (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n)) :
    ∃ r, eval Round.program.library (Source.view (snapshot s)) r n.node.guard = .ok (.b true) := by
  obtain ⟨frame,pc,mem,_⟩ := normalized_offer norm
  have full := (Invariant.reachable_layout init.1 reach).1
  obtain ⟨active,_⟩ := resolve_necessary Invariant.installed_verify full (normalized_at pc norm)
  have on := (List.mem_filter.mp (show n.node ∈ guards Round.program s frame from
    by rw [active]; simp)).2
  change yes (eval Round.program.library (restrict Round.program.schema n.node.point (snapshot s))
    frame.env n.node.guard) = true at on
  rw [actual_view mem] at on
  exact ⟨frame.env,by unfold yes at on; split at on <;> first | assumption | contradiction⟩

theorem one_message {who args x out y z}
    (run : eval lib snap env (Flow.grantOne (Deal.msg who k args)) = .ok out)
    (hit : Has (.pair y (.pair (.key "文本" x) z)) out) :
    k = x ∧ eval lib snap env who = .ok y ∧ eval lib snap env args = .ok z := by
  rw [Flow.grantOne,E.one,eval.eq_4] at run
  obtain ⟨_,body,eq⟩ := ok_bind run
  cases eq
  obtain ⟨_,_,_,eq,mem⟩ := hit
  cases eq
  cases List.mem_singleton.mp mem
  obtain ⟨_,_,recipient,inner,eq⟩ := Event.Routes.pair_run body
  cases eq
  obtain ⟨_,_,tag,payload,eq⟩ := Event.Routes.pair_run inner
  cases eq
  rw [txt,E.key,eval.eq_1] at tag
  cases tag
  exact ⟨rfl,recipient,payload⟩

theorem no_message {out x} (run : eval lib snap env Flow.silent = .ok out)
    (mem : Has x out) : False := by
  rw [Flow.silent,E.empty,eval.eq_1] at run
  cases run
  obtain ⟨_,_,_,eq,hit⟩ := mem
  cases eq;contradiction

theorem decode_words {xs ys} (h : Machine.keys "文本" (.many .seq Casting.textT xs) = .ok ys) :
    xs = ys.map (V.key "文本") := by
  induction xs generalizing ys with
  | nil => cases h;rfl
  | cons v vs ih =>
    simp only [Machine.keys,Casting.textT,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      pure_bind,List.mapM_cons] at h
    obtain ⟨_,one,rest⟩ := ok_bind h
    obtain ⟨_,more,eq⟩ := ok_bind rest
    cases eq
    split at one <;> try contradiction
    split at one <;> try contradiction
    rename_i same
    have sort := beq_iff_eq.mp same
    cases one
    rw [sort,ih more];rfl

end Joint.ModuleSupport.Notice
