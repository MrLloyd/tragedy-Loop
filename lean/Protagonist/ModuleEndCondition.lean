import Protagonist.ModuleEndSource

/-! AHR.R3 的角色范围是实际制作的普通卡且仍在居民表中。居民包括
    未移除尸体。临时工？没有独立制作行，模仿犯不能复制触发资格。 -/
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


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

def faceTest := (castFace row).eq (.un .just (single (role "强迫症")))
def residentTest := Round.residents.has row.first
def threshold := le (.n 3) (.bin .add (Stock.localPlot row.first) Stock.meter)
def clause := every [Casting.ordinary row,faceTest,recorded,residentTest,threshold]

def eligible (x : Slot) := x.front == "强迫症" && x.back.isNone
def roleTest (x : Slot) := eligible x && (x.sources.isEmpty || included x)
def weight (p : Panel) (a : String) := decide (3 ≤ p.localPlot a + p.meter)
def total (g : Input) (d : Digits) (p : Panel) (a : String) :=
  Make.ordinary a && eligible (slot g d a) && ((slot g d a).sources.isEmpty || included (slot g d a)) &&
    (residentsAt p).contains a && weight p a

theorem face_at {lib snap} (look : (d.given g).lookup a = some w) (ctx : Row)
    (eq : facesOnly w = facesOnly x) :
    eval lib snap (context g d a ctx) faceTest = .ok (.b (eligible x)) := by
  have test := (displayed (lib:=lib) (snap:=snap) look ctx).1
  obtain ⟨front,back⟩ := Prod.mk.inj eq
  rw [faceTest,E.eq,eval.eq_5,test]
  cases hb : x.back <;>
    simp [eligible,Real.pair,front,back,hb,role,E.pair,E.key,v,single,eval.eq_5,eval.eq_4,
      eval.eq_1,Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure] <;>
    apply Bool.eq_iff_iff.mpr <;> simp

theorem regular {lib snap body} (ctx : Row)
    (read : eval lib snap ctx body = .ok (.key "卡" a)) :
    eval lib snap ctx (no ((klist "卡" ["局外人","模仿犯"]).has body)) = .ok (.b (Make.ordinary a)) := by
  rw [no,Death.eval_at_un _ (in_list read _)]
  simp [Unary.apply,Make.ordinary]
  apply Bool.eq_iff_iff.mpr
  simp

theorem resident (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (ctx : Row)
    (arg : eval judgements (view 80 u) ctx row.first = .ok (.key "卡" a)) :
    eval judgements (view 80 u) ctx residentTest = .ok (.b ((residentsAt e.start.post).contains a)) := by
  have b := h.board dec init
  obtain ⟨xs,read,perm⟩ := b.people init h.reach live_80 ctx
  obtain ⟨zs,gone,same⟩ := b.bodies (Position.reachable_position init.1 h.reach) judgements ctx
  have all : eval judgements (view 80 u) ctx Round.residents =
      .ok (.many .seq cardT ((xs ++ zs).map (V.key "卡"))) := by
    rw [Round.residents,E.cat,Death.eval_at_bin _ read gone,List.map_append];rfl
  rw [residentTest,E.has,Death.eval_at_bin _ all arg]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simpa [residentsAt] using (perm.append same).mem_iff (a := a)

theorem one (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (ctx : Row) (mem : a ∈ d.ns) :
    eval judgements (view 80 u) (context g d a ctx) clause = .ok (.b (total g d e.start.post a)) := by
  let atRow := context g d a ctx
  have name : eval judgements (view 80 u) atRow row.first = .ok (.key "卡" a) := by
    rw [E.first,row,v,eval.eq_4,eval.eq_2];rfl
  have check : eval judgements (view 80 u) atRow (Casting.ordinary row) = .ok (.b (Make.ordinary a)) :=
    regular atRow name
  rw [show clause = both (Casting.ordinary row) (every [faceTest,recorded,residentTest,threshold]) from rfl,
    both,Death.eval_cond check]
  by_cases base : Make.ordinary a = true
  · rw [if_pos base]
    have member := (CastWire.reordered dec).subset mem
    obtain ⟨w,look,src,part⟩ := ordinary dec init member base
    have read := face_at (lib:=judgements) (snap:=view 80 u) look ctx src.1
    rw [show every [faceTest,recorded,residentTest,threshold] = both faceTest (every [recorded,residentTest,threshold]) from rfl,
      both,Death.eval_cond read]
    by_cases yes : eligible (slot g d a) = true
    · rw [if_pos yes]
      have known := beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1
      have original : Real.host a ∈ g.names := by
        have temp : a ≠ "临时工？" := fun eq => (cast dec init).hidden (eq ▸ member)
        simpa [Real.host,temp] using member
      have board := h.board dec init
      have plot := board.local_plot (listed dec init original) (by decide) name
      have n : eval judgements (view 80 u) atRow threshold = .ok (.b (weight e.start.post a)) :=
        enough (Death.eval_at_bin .add plot (board.gauge_value _ _)) 3
      have done : eval judgements (view 80 u) atRow (.b true) = .ok (.b true) := by rw [E.b,eval.eq_1];rfl
      simp only [total,base,yes,Bool.true_and,Bool.and_assoc]
      have both := and_eval (source_eval loaded look ctx part src known)
        (and_eval (resident h dec init atRow name) (and_eval n done))
      simpa only [Bool.and_true] using both
    · rw [if_neg yes,E.b,eval.eq_1]
      simp [total,yes];rfl
  · rw [if_neg base,E.b,eval.eq_1]
    simp [total,base];rfl

end ConditionCard

end Joint.ModuleSupport.Delta
