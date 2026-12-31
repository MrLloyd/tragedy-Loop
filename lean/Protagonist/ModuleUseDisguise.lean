import Protagonist.ModuleUseCompleted
import Protagonist.ModuleUseAlternate

/-! 从实际选项中提取 207 号的冒称。所称身份的解码使用相同的制作域，不能落到空默认值。 -/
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

theorem selected_real (init : Start q (d.json seed g) root)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m) {aud menu}
    (sel : n.node.offer = .select aud menu) :
    ∃ x out, eval Round.program.library (Source.view (snapshot s)) [] menu = .ok out ∧
      Has x out ∧ env = [("输入",x)] := by
  obtain ⟨_,_,_,tr⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  obtain ⟨_,empty,_,_,offer⟩ := resolve_necessary Invariant.installed_verify
    (Invariant.reachable_layout init.1 read.prev).1 (normalized_at tr.pc read.norm)
  have inside := (Rule.Space.Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr read.lab)).2
  rw [actual_view tr.mem,sel,bindOffer] at offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,_,offer⟩ := ok_bind offer
  obtain ⟨_,source,ok⟩ := ok_bind offer
  split at ok
  case h_2 => cases ok
  simp only [Pure.pure,Except.pure,Except.ok.injEq] at ok
  have pick := Prod.mk.inj ok
  rw [← (Prod.mk.inj pick.2).1] at inside
  change l.values ∈ List.map (fun v => [v]) _ at inside
  obtain ⟨x,seen,eq⟩ := List.mem_map.mp inside
  obtain ⟨_,bind,rfl⟩ := read.origin.values
  rw [← (Prod.mk.inj pick.2).2,← eq] at bind
  cases bind
  rw [empty]
  exact ⟨x,_,source,⟨_,_,_,rfl,seen⟩,rfl⟩

def disguise (k : String) :=
  V.pair (.key "文本" "揭示") (.many .seq Casting.textT [.key "文本" k])

theorem named_alternative (init : Start q (d.json seed g) root)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (point : n.node.point = 207)
    (claim : eval Round.program.library (Source.view (snapshot s)) env Friendly.fakeRole =
      .ok (.key "身份" k)) :
    ∃ out, eval Round.program.library (Source.view (snapshot s)) [] Deal.ninjaNames = .ok out ∧
      Has (.key "身份" k) out := by
  have only : n.node ∈ Round.program.nodes.filter (·.point == 207) :=
    List.mem_filter.mpr ⟨read.origin.node,beq_iff_eq.mpr point⟩
  change n.node ∈ [Rule.Progress.row "忍者替换" 0] at only
  have node := List.mem_singleton.mp only
  obtain ⟨x,out,source,here,rfl⟩ := selected_real init read (aud:=History.author)
    (menu:=Friendly.ninjaMenu) (by rw [node];rfl)
  obtain ⟨ty,xs,ys,opts,rfl,each⟩ := Event.Routes.each_collected source
  obtain ⟨_,_,_,eq,mem⟩ := here
  cases eq
  obtain ⟨z,hit,prior,made⟩ := each x mem
  have code : expect Round.program firstNode [] "" ninjaNames (seqT roleT) = .ok () := rfl
  obtain ⟨_,checked⟩ := verify_checked Invariant.installed_verify first_mem
  obtain ⟨_,ran,typed⟩ := checked_eval checked (Invariant.reachable_layout init.1 read.prev).1
    (vacuous []) code
  rw [Rule.Source.actual_view first_mem,opts] at ran
  cases ran
  obtain ⟨_,e,terms⟩ := typed_many typed
  cases e
  obtain ⟨name,rfl⟩ := typed_key (terms _ hit)
  have label : x = disguise name := by
    simp only [Round.act,Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,txt,E.key,
      E.pair,Deal.text,Casting.v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1] at made
    cases made
    rfl
  subst x
  have needle : eval Round.program.library (Source.view (snapshot s)) [("输入",disguise name)]
      (argAt Flow.x.second 0) = .ok (word name) := by
    rw [argAt,Casting.get,eval.eq_5,nth,eval.eq_5,E.second,eval.eq_4,
      Flow.x,Casting.v,eval.eq_2,E.n,eval.eq_1,txt,E.key,eval.eq_1]
    rfl
  have vals : eval Round.program.library (Source.view (snapshot s)) [("输入",disguise name)]
      Deal.ninjaNames = .ok (.many .seq roleT xs) :=
    (SameBatch.omission _ _ "输入" _ [] _ (by decide +kernel) []).trans opts
  have defaultRole : eval Round.program.library (Source.view (snapshot s)) [("输入",disguise name)]
      (role "") = .ok (.key "身份" "") := by rw [role,E.key,eval.eq_1];rfl
  have looked := converts (name:="所称") (by decide) (by decide +kernel) needle vals defaultRole
    (fun a h => typed_key (terms a h)) hit
  cases (V.key.inj (Except.ok.inj (looked.symm.trans claim))).2
  exact ⟨_,opts,_,_,_,rfl,hit⟩

end Joint.ModuleSupport.Notice.Use
