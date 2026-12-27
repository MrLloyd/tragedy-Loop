import Rules.EventProgressGraph
import Rules.EventProgressEntry
import Finite.EventNoTail

namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine

set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def suffix (lib : Library) (k : String) := ((locate k lib).map Prod.snd).getD []
def eventBody := suffix Round.program.library advancing.key
def singleBody := suffix eventBody advanceOne.key
def catalogueBody := suffix singleBody plans.key

theorem actual_links :
    locate advancing.key Round.program.library = some (advancing,eventBody) ∧
    locate advanceOne.key eventBody = some (advanceOne,singleBody) ∧
    locate plans.key singleBody = some (plans,catalogueBody) ∧
    locate plans.key Round.program.library = some (plans,catalogueBody) :=
  ⟨rfl,rfl,rfl,rfl⟩

def Loaded (s : State) (i : Nat) :=
  ∃ xs, s.now.lookup "eventTracks" = some xs ∧ Bound.Within (stageCount-i) xs
def Closed (s : State) (i : Nat) :=
  i+1 = stageCount → s.now.lookup "tailSegments" = some (.many .seq Casting.textT [])

theorem opening_budget {s n l u}
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (start : (n.node.key = "七事件" ∧ n.node.point = 301) ∨ n.node.key = "七调用") :
    Loaded u 0 := by
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  rcases start with ⟨k,point⟩|k
  · have rows : n.node ∈ atKey Round.program "七事件" :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr k⟩
    rw [entry_rows] at rows
    have patch : n.node.effect.patch = onOccurrence := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
      rcases rows with eq|eq|eq
      · rw [eq] at point; contradiction
      all_goals rw [eq]; rfl
    have here : ("eventTracks",repeatFor directPlan) ∈ n.node.effect.patch := by
      rw [patch]; exact List.mem_iff_getElem?.mpr ⟨17,rfl⟩
    obtain ⟨_,_,v,_,_,computed,read⟩ := commit_lookup exec bind here
    exact ⟨v,read,Bound.initial_fit actual_links.2.2.2 computed⟩
  · have rows : n.node ∈ atKey Round.program "七调用" :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr k⟩
    have whereAt : atKey Round.program "七调用" = [entryAt 4] := rfl
    rw [whereAt,List.mem_singleton] at rows
    have here : ("eventTracks",one (plan calledKey)) ∈ n.node.effect.patch := by
      rw [rows]; exact List.mem_iff_getElem?.mpr ⟨14,rfl⟩
    obtain ⟨_,_,v,_,_,computed,read⟩ := commit_lookup exec bind here
    exact ⟨v,read,Bound.called_fit actual_links.2.2.2 computed⟩

def Pick (q : E) := (q = Joint.first impactT all ∨ q = selectedItems) ∨ q = isolationChoice
theorem choice_data {n : Node} {i}
    (member : n ∈ Round.program.nodes) (key : n.key = address "七段" i) (hi : i < stageCount) :
    n.point = 310 ∧ n.effect.patch = prep ∧ ∃ q, n.effect.pre = saved q ∧ Pick q := by
  have rows : n ∈ atKey Round.program (address "七段" i) :=
    List.mem_filter.mpr ⟨member,beq_iff_eq.mpr key⟩
  rw [stage_rows i hi] at rows
  have shape : choosing i = [chosenAt i 0,chosenAt i 1,chosenAt i 2] := rfl
  rw [shape] at rows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
  rcases rows with rfl|rfl|rfl
  · exact ⟨rfl,rfl,_,rfl,.inl (.inl rfl)⟩
  · exact ⟨rfl,rfl,_,rfl,.inl (.inr rfl)⟩
  · exact ⟨rfl,rfl,_,rfl,.inr rfl⟩

theorem tracks_granted :
    grant Round.program.schema 310 .now "eventTracks" = some stagesT := by decide +kernel
theorem selected_granted :
    grant Round.program.schema 310 .now "eventSelected" = some rowT := by decide +kernel
theorem tail_granted :
    grant Round.program.schema 314 .now "tailSegments" = some (seqT Casting.textT) := by decide +kernel

theorem advance_budget {s n l u i}
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = address "七段" i) (hi : i < stageCount) (loaded : Loaded s i) :
    Loaded u (i+1) ∧ Closed u i := by
  obtain ⟨pt,patch,q,pre,_⟩ := choice_data member key hi
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  have hw : ("eventTracks",queue) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨before,mid,after,write,installed,computed,read⟩ := commit_lookup exec bind hw
  obtain ⟨xs,saved,bound⟩ := loaded
  have frozen : (restrict Round.program.schema n.node.point mid).now.lookup "eventTracks" = some xs := by
    rw [pt,restrict,visible_lookup tracks_granted]
    refine ((install_frame installed).2.2 "eventTracks" (.inl ?_)).trans saved
    rw [writes_names (p := Round.program) (n := n.node) (s := snapshot s) (env := env ++ n.env) write,pre]
    simp [Event.saved]
  obtain ⟨a,b,c,_⟩ := actual_links
  have progress := Bound.progression a b c frozen bound computed
  rw [Nat.sub_sub] at progress
  refine ⟨⟨after,read,progress⟩,?_⟩
  intro last
  rw [last,Nat.sub_self] at progress
  have hw' : ("tailSegments",tailRecord) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩
  obtain ⟨_,_,_,pre',mid',eq,lookup⟩ := commit_lookup exec bind hw'
  cases Except.ok.inj (write.symm.trans pre')
  cases Except.ok.inj (installed.symm.trans mid')
  rw [Bound.no_tail computed progress] at eq
  cases eq
  exact lookup

end Rule.Event.Evidence
