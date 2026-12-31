import Protagonist.ModuleEventBatchPoint
import Protagonist.ModuleIncidentFields
import Protagonist.ModuleEventAreaDebit
import Protagonist.ModuleEventQuiet

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}


/-! 实际积中的一行恰有每轨一个分量。保留空选择的回落值。 -/
open Rule.Space Rule.Event.Evidence
variable {xs : List V} {factor : E} {ty : Ty}

def RowSize (j : Nat) (x : V) := ∃ t ys, x = .many .seq t ys ∧ ys.length = j
def SizedTable (j : Nat) (x : V) := ∀ row, Has row x → RowSize j row

theorem accumulate_size {xs : List V} {a z : V} {f : V → V → Result V}
    (j : Nat) (start : SizedTable j a) (done : xs.foldlM f a = .ok z)
    (next : ∀ k u x v, SizedTable k u → f u x = .ok v → SizedTable (k+1) v) :
    SizedTable (j + xs.length) z := by
  induction xs generalizing a j with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨b,made,rest⟩ := ok_bind done
    rw [List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
    exact ih _ (next j a x b start made) rest

theorem product_size (source : eval lib snap env factor = .ok (.many .seq ty xs))
    {tp : Ty} (run : eval lib snap env (Rule.Joint.product tp factor) = .ok out) :
    SizedTable xs.length out := by
  rw [Rule.Joint.product,eval.eq_8,source] at run
  obtain ⟨_,ini,loop⟩ := ok_bind (show (do
    let z ← eval lib snap env (E.one .seq (E.empty .seq (Rule.Joint.part tp)))
    xs.foldlM (fun a x => eval lib snap (("本因子",x)::("备选积",a)::env)
      (flat "旧行" (v "备选积") (Rule.Joint.row tp)
        (collect "本项" (v "本因子") (Rule.Joint.row tp) ((v "旧行").cat (.one .seq (v "本项")))))) z)
      = _ from run)
  rw [← Nat.zero_add xs.length]
  refine accumulate_size 0 ?_ loop ?_
  · rw [E.one,eval.eq_4,E.empty,eval.eq_1] at ini
    cases ini
    rintro x ⟨_,_,_,eq,m⟩
    cases eq
    cases List.mem_singleton.mp m
    exact ⟨_,[],rfl,rfl⟩
  intro k a factor b good step row hrow
  obtain ⟨_,_,_,prev,rfl,_,back⟩ := flat_trace step
  obtain ⟨_,_,_,eq,m⟩ := hrow
  cases eq
  simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at prev
  cases prev
  obtain ⟨old,prior,_,⟨_,_,_,q⟩,here⟩ := back _ m
  obtain ⟨_,_,_,inside,eq,find⟩ := Event.Routes.each_collected q
  cases eq
  obtain ⟨part,hm,_,e⟩ := find row here
  obtain ⟨t,ys,eq,len⟩ := good _ ⟨_,_,_,rfl,prior⟩
  subst old
  simp [E.cat,E.one,v,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need] at e
  cases e
  exact ⟨_,ys ++ [part],rfl,by simp [len]⟩

theorem table_size {P : String → Prop} (held : Stored P snap.now)
    {term : E} (pick : term = Rule.Joint.first Event.impactT Event.all ∨ term = Event.selectedItems)
    (read : eval Round.program.library snap env term = .ok out) :
    RowSize 0 out ∨ RowSize (Width snap.now) out := by
  rcases event_pick pick read with rfl|⟨_,table,m⟩
  · exact .inl ⟨_,[],rfl,rfl⟩
  change eval Round.program.library snap env (Casting.expr "G8.组合") = _ at table
  rw [Casting.expr,eval.eq_9,actual_table] at table
  obtain ⟨a,_,run⟩ := ok_bind table
  change eval eventLib snap [("_单位",a)] Event.table.body = _ at run
  unfold Event.table pureDef at run
  obtain ⟨_,_,source,seen,_⟩ := Agree.kept run m
  change eval eventLib snap _ (Rule.Joint.product Event.impactT strata) = _ at source
  have extract := source
  rw [Rule.Joint.product,eval.eq_8] at extract
  obtain ⟨groups,result,_⟩ := ok_bind extract
  obtain ⟨_,saved,ys,rfl,_⟩ := held
  have domain : eval eventLib snap [("_单位",a)] Event.tracksIndex =
      .ok (.many .seq .nat ((List.range ys.length).map V.n)) :=
    Death.eval_at_un .range (show eval eventLib snap _ Event.tracks.size = .ok (.n ys.length)
      from Death.eval_at_un .len (Deal.Evidence.field_now saved))
  obtain ⟨_,eq,size⟩ := collect_width (by decide) domain result
  cases eq
  simp only [List.length_map,List.length_range] at size
  right
  simpa only [Width,Invariant.items,saved,size] using product_size result source out seen

theorem payload_size {j : Nat} {term : E} (size : RowSize j input)
    (known : eval lib snap env term = .ok input)
    (run : eval lib snap env (Rule.Joint.payloads ty term) = .ok out) : RowSize j out := by
  obtain ⟨_,_,rfl,same⟩ := size
  obtain ⟨_,eq,len⟩ := collect_width (by decide) known run
  exact ⟨_,_,eq,len.trans same⟩

end Joint.ModuleSupport.Origin.Track
