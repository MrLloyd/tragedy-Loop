import Protagonist.ModuleEndDemandSafe
import Protagonist.ModuleEventBefore

/-! 311 同批消息的主死来源不是事件自带公告。按实际的组合、隔离、
    缺省和提交逐项检查其第十八列，排除额外的主死来源。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


open Origin.Track Rule.Event
def NoHero (v : V) := v ≠ .key "文本" "主人公死亡"
def PlainRow := InPath NoHero Origin.payloadPath

def leaf : E → List Way → Bool
  | .lit (.key _ k),[] => k != "主人公死亡"
  | _,_ => false

theorem raw_no_hero {ds}
    (shape : inspect leaf expr ds = true) (run : eval lib snap env expr = .ok val) :
    InPath NoHero ds val := by
  apply inspect_ok (valid := fun _ => True) _ _ shape trivial run
  · intros;trivial
  intro env _ x path tag val read
  unfold leaf at tag
  split at tag <;> try contradiction
  rw [eval.eq_1] at read
  cases read
  intro eq
  exact bne_iff_ne.mp tag (V.key.inj eq).2

theorem safe_entry (P : String → Prop) (snap : Snapshot) : Accepted P snap PlainRow := by
  have checked : recipes.all (fun b => b.formulae.all (fun f => match f.body with
      | .bind _ e _ => Rule.Source.inspect leaf e trackPath
      | _ => false)) := by decide +kernel
  intro b inside k mem allowed f part tail body i _ _ eq result run
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked _ inside) _ part
  rw [eq] at ok
  exact raw_no_hero ok run

theorem at_311 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (pc : s.pc = pcAt n.node.key)
    (mem : n.node ∈ Round.program.nodes) (pt : n.node.point = 311) : Batch PlainRow s.now := by
  obtain ⟨_,_,_,_,_,_,before⟩ := previous init.1 prev pc mem pt
  obtain ⟨j,hi,key⟩ := before.key
  refine Track.selected before.actual.run before.actual.mem key hi (tracks_at init dec before.prev)
    ?_ ?_ (safe_entry _ _) ?_
  · exact .inl rfl
  · intro lib s env out run
    exact raw_no_hero (ds := trackPath) (by decide +kernel) run
  · intro env out run
    exact raw_no_hero (ds := .right :: Origin.payloadPath) (by decide +kernel) run

theorem last_column {lib snap env x ds n out}
    (ok : ∀ y, eval lib snap env x = .ok y → InPath NoHero (List.replicate n .right ++ ds) y)
    (read : eval lib snap env (Event.afterCols n x) = .ok out) : InPath NoHero ds out := by
  induction n generalizing ds out with
  | zero => exact ok _ read
  | succ n ih =>
    rw [Event.afterCols,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at read
    apply unright _ read
    intro z h
    apply ih _ h
    intro y got
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using ok y got

theorem readNotices {lib snap env out} (h : Batch PlainRow snap.now)
    (read : eval lib snap env notices = .ok out) : InPath NoHero kindPath out := by
  obtain ⟨xs,held,tags⟩ := h
  rw [Origin.notices,flat,eval.eq_8] at read
  obtain ⟨_,source,rest⟩ := ok_bind read
  cases Except.ok.inj ((field_now held).symm.trans source)
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine accumulates (InPath NoHero kindPath) ?_ rest ?_
  · rintro _ ⟨_,_,_,eq,h⟩
    cases eq; contradiction
  intro prev y z m previous step x here
  rcases Agree.from_cat step here with ⟨_,e,h⟩|⟨_,e,h⟩
  · simp [acc,v,eval.eq_2,List.lookup_cons,need] at e
    cases e
    exact previous x h
  · have selected := tags y ⟨_,_,_,rfl,m⟩
    apply (last_column (ds := kindPath) _ e) x h
    intro w same
    rw [v,eval.eq_2] at same
    cases same
    exact selected


end Prior

end Joint.ModuleSupport.Delta
