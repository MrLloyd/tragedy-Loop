import Protagonist.ModuleTitleTable
import Protagonist.ModuleNoticeReward

/-! 情报商从实际 F2 通过的副线中选中一项，向席位发送其真标题。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


def other (k : String) :=
  V.pair (.key "文本" "公开X") (.many .seq Casting.textT [.key "文本" k])

theorem selected {who menu}
    (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire)
    (lab : l ∈ n.labels) (sel : n.node.offer = .select who menu) :
    ∃ r x out, eval Round.program.library (Source.view (snapshot s)) r menu = .ok out ∧
      Has x out ∧ env = ("输入",x)::n.env := by
  obtain ⟨frame,_,mem,_,_,offer⟩ := normalized_offer norm
  have inside := (Rule.Space.Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr lab)).2
  rw [actual_view mem,sel,bindOffer] at offer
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
  obtain ⟨_,bind,rfl⟩ := h.values
  rw [← (Prod.mk.inj pick.2).2,← eq] at bind
  cases bind
  exact ⟨_,x,_,source,⟨_,_,_,rfl,seen⟩,rfl⟩

theorem was_chosen {names : List String} {out x}
    (side : snap.now.lookup "x" = some (.many .seq ruleT (names.map (V.key "规则"))))
    (run : eval lib snap env Friendly.publishMenu = .ok out) (inside : Has x out) :
    ∃ k ∈ names, x = other k := by
  obtain ⟨_,_,_,read,rfl,each⟩ := Event.Routes.each_collected run
  obtain ⟨_,_,_,eq,mem⟩ := inside
  cases eq
  obtain ⟨r,hit,_,made⟩ := each x mem
  obtain ⟨_,_,all,valid,_⟩ := kept (x:=r) read ⟨_,_,_,rfl,hit⟩
  rw [field_now side] at all
  cases all
  obtain ⟨_,_,_,eq,mem⟩ := valid
  cases eq
  obtain ⟨k,named,rfl⟩ := List.mem_map.mp mem
  refine ⟨k,named,?_⟩
  simp only [Round.act,Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,txt,E.key,
    E.pair,Deal.text,v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1] at made
  cases made
  rfl

theorem reading_other (snap : Snapshot) (env : Row) (k : String) :
    Looking snap (("输入",other k)::env) k := by
  intro prev x
  rw [menu_x,Friendly.argAt,Casting.get,eval.eq_5,nth,eval.eq_5,E.second,eval.eq_4,
    Flow.x,v,eval.eq_2,E.n,eval.eq_1,txt,E.key,eval.eq_1]
  rfl

theorem observed_other (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire) (lab : l ∈ n.labels)
    (point : n.node.point = 208) (inside : m ∈ old) (kind : m.kind = "公开X") (args : m.args = [title]) :
    (g.p.x.any fun k => ModuleSupport.titleOf seed.m k == some title) = true := by
  have only : Round.program.nodes.filter (·.point == 208) = [Rule.Progress.row "公开异规" 0] := rfl
  have pos : n.node ∈ Round.program.nodes.filter (·.point == 208) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  rw [only,List.mem_singleton] at pos
  obtain ⟨r,x,out,read,here,rfl⟩ := selected norm h lab
    (who:=History.author) (menu:=Friendly.publishMenu) (by rw [pos];rfl)
  have side : (Source.view (snapshot s)).now.lookup "x" = some
      (.many .seq ruleT (g.p.x.map (V.key "规则"))) := by
    rw [Source.view,restrict,visible_lookup
      (show grant Round.program.schema 310 .now "x" = some (seqT ruleT) from rfl)]
    exact configured dec init reach (show "x" ∈ Casting.layout.map Prod.fst from by decide)
  obtain ⟨k,choice,rfl⟩ := was_chosen side read here
  obtain ⟨y,z,mem,_,decoded⟩ := Tagged.message h.decoded inside
  rw [kind] at mem
  rw [args] at decoded
  have body := h.read
  rw [actual_view h.node,pos] at body
  change eval _ _ _ (Finale.publicMsg "公开X" (Deal.fields [Friendly.titleOf menu_x])) = _ at body
  have got := (one_message body mem).2.2
  rw [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,eval.eq_5,E.one,eval.eq_4] at got
  obtain ⟨_,first,tail⟩ := ok_bind got
  obtain ⟨_,name,one⟩ := ok_bind first
  obtain ⟨actual,matchKey,rfl⟩ := actual_name (row_mode dec init reach h)
    (reading_other _ _ k) ((sides_actual dec init).other _ choice) name
  cases one
  rw [E.empty,eval.eq_1] at tail
  cases tail
  cases decoded
  exact List.any_eq_true.mpr ⟨_,choice,beq_iff_eq.mpr matchKey⟩

end Joint.ModuleSupport.Notice
