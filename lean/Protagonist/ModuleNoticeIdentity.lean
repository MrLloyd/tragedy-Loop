import Protagonist.ModuleNoticeFive
import Protagonist.ModuleNoticeInner
import Protagonist.ModuleNoticeSix

/-! 首列实收的每项身份约束。无关条目保持原默认值，X、当事人、同身份、拒绝、揭示和声明各自取同一路径。 -/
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

theorem friendly_case (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who) (use : ActualRead root t v.seat u)
    (kind : u.kind = "友好声明") :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  have rel : Action.relevant u.msg = true := by rw [Action.relevant,← Read.kind,kind];rfl
  obtain ⟨s,after,n,l,ms,env,mid,raw,old,post,wire,m,read⟩ := locate_read init use rel
  have pos := read.pos
  rw [kind] at pos
  have valid : n.node.point ∈ [53,200,205] := List.contains_iff_mem.mp pos
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with point|point|point
  · exact five_case dec init seat read kind point
  · exact six_case dec init seat read kind point
  · exact inner_case dec init read kind point

theorem identity_rows {vs} (cols : q.target = v :: vs)
    (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (loaded : ∃ p, Make.loadSlots seed.m p = .ok g.p) (seat : v.seat ∈ who)
    (reach : Reach Round.program root t) (nonFS : q.header.m ≠ "FS") :
    ∀ r ∈ (observed t q v).notifications, Origins.IdentityOK (observed t q v) (exactScope seed g d) d r := by
  intro r mem
  have use := active_notice init reach nonFS mem
  by_cases revealed : r.kind = "揭示"
  · exact (full_disclosure dec init loaded seat nonFS use revealed).2
  by_cases deny : r.kind = "拒绝"
  · have rel : Action.relevant r.msg = true := by rw [Action.relevant,← Read.kind,deny];rfl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := locate_read init use rel
    have pos := read.pos
    rw [deny] at pos
    exact denial dec init seat read loaded deny (beq_iff_eq.mp pos)
  by_cases friend : r.kind = "友好声明"
  · exact friendly_case dec init seat use friend
  by_cases same : r.kind = "同身份"
  · have rel : Action.relevant r.msg = true := by rw [Action.relevant,← Read.kind,same];rfl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := locate_read init use rel
    exact mimic dec init seat read same
  rw [Origins.IdentityOK]
  split
  · rename_i msg;exact False.elim (revealed (congrArg Prod.fst msg))
  · rename_i msg;exact False.elim (deny (congrArg Prod.fst msg))
  · rename_i msg;exact False.elim (friend (congrArg Prod.fst msg))
  · rename_i msg;exact False.elim (same (congrArg Prod.fst msg))
  · rename_i msg;exact read_second dec init use msg
  · rename_i msg
    obtain ⟨mode,first⟩ := read_first dec init use msg
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mode,beq_iff_eq.mpr first⟩
  · rename_i day a msg
    change match day.toNat? with
      | none => True
      | some n =>
        match q.header.calendar.lookup n with
        | none => True
        | some (title,_) => ∃ note key, d.ordered.lookup n = some (title,note,key,a)
    split
    · trivial
    · rename_i n parsed
      split
      · trivial
      · rename_i onDay
        exact selected_actor cols dec init use msg parsed onDay
  · trivial


end Joint.ModuleSupport.Notice.Use
