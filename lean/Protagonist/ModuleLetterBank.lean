import Protagonist.ModuleLetterRaised
import Protagonist.ModuleLetterDuring

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}

def bank := Real.boardKeys ++ ["roster","letters","m"]
def Measured (snap : Snapshot) (u : State) := ∀ k ∈ bank, snap.now.lookup k = u.now.lookup k

theorem view_bank (e : Transit t u l n env guard out) :
    Measured (Rule.Progress.view n.node.point t) t := by
  rw [any_view e.mem]
  have all : bank.all (fun k => (grant Round.program.schema 0 .now k).isSome) = true := by
    decide +kernel
  intro k mem
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all k mem)
  exact window read

theorem Measured.fields (b : Measured snap u) (dec : Decoded s g cap i d)
    (init : Start q (d.json s g) root) (reach : Reach Round.program root u)
    (ll : ModuleLL root.now) (order : xs ∈ Finale.orders.map Prod.snd)
    (saved : u.now.lookup "letters" = some (Texts xs)) : LetterFields g xs snap := by
  refine ⟨(b "m" (by decide)).trans (always init.1 ll reach).1,?_,?_,
    (b _ (by decide)).trans saved,order⟩
  · exact (b "y" (by decide)).trans (configured dec init reach (k:="y") (by decide))
  · exact (b "x" (by decide)).trans (configured dec init reach (k:="x") (by decide))

theorem Measured.board (b : Measured snap u) (dec : Decoded s g cap i d)
    (init : Start q (d.json s g) root) (reach : Reach Round.program root u)
    (pc : u.pc = pcAt k) (later : k ∉ beforeReset) (settled : k ∉ Plot.awaySites)
    (seat : a ∈ who) : Real.Board s g d u.now (Received u a) snap :=
  Real.board_at dec init reach pc later settled seat (fun _ m => b _ (List.mem_append_left _ m))

def bankAt (n : Node) :=
  if ["五任意","交替"].contains n.key then
    (bank ++ ["死亡","沟通"]).all (stableField n) &&
    containsWrite n.effect.patch "phase" (if n.key == "交替" then txt "9" else Phase.onEnd "6")
  else if n.key == "拒绝判定" then
    ("phase" :: bank).all fun k => k == "meter" || stableField n k
  else true

theorem bank_graph : Round.program.nodes.all bankAt = true := by decide +kernel

theorem after_tick (e : Transit t u l n env guard out)
    (key : n.node.key = "五任意" ∨ n.node.key = "交替") :
    Measured (Rule.Progress.view n.node.point t) u ∧
    (∀ m ∈ ["死亡","沟通"], u.now.lookup m = t.now.lookup m) ∧
    containsWrite n.node.effect.patch "phase" (if n.node.key == "交替" then txt "9" else Phase.onEnd "6") := by
  have entry := List.all_eq_true.mp bank_graph _ e.mem
  rw [bankAt,if_pos (List.contains_iff_mem.mpr (by simpa using key)),Bool.and_eq_true] at entry
  refine ⟨fun k mem => (view_bank e _ mem).trans (e.unchanged ?_).symm,fun m mem => e.unchanged ?_,entry.2⟩
  · exact List.all_eq_true.mp entry.1 _ (List.mem_append_left _ mem)
  exact List.all_eq_true.mp entry.1 _ (List.mem_append_right _ mem)

theorem accepted (e : Transit t u l n env guard out)
    (key : n.node.key = "拒绝判定") {deny} (shape : Gift.ResponseAt n.node deny)
    (yes : eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env) deny =
      .ok (.b false)) (reach : Complete Round.program.schema (snapshot u)) :
    Measured (Rule.Progress.view n.node.point t) u ∧
    u.now.lookup "phase" = t.now.lookup "phase" ∧
    ∃ vs, eval Round.program.library (Rule.Progress.view n.node.point t) (env ++ n.env)
      Friendly.contacts = .ok (.many .seq cardT vs) ∧ u.now.lookup "沟通" = some (.many .seq cardT vs) := by
  have test := List.all_eq_true.mp bank_graph _ e.mem
  rw [bankAt,key,if_neg (by decide),if_pos (by decide)] at test
  have stable (k) (m : k ∈ "phase" :: bank) (ne : k ≠ "meter") : stableField n.node k = true :=
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp test k m)).resolve_left (by simp [ne])
  unfold Rule.Progress.view at yes
  refine ⟨?_,e.unchanged (stable _ List.mem_cons_self (by decide)),?_⟩
  · intro k mem
    by_cases same : k = "meter"
    · subst k
      have writes : ("meter",E.cond deny Friendly.refusalMeter (Casting.f "meter")) ∈ n.node.effect.patch := by
        rw [shape.2.2.1];exact List.mem_cons_self ..
      obtain ⟨_,run,look⟩ := simple_lookup e.run e.bound shape.2.1 writes
      rw [Death.eval_cond yes,if_neg (by decide),Casting.f,eval.eq_3,readAt] at run
      exact (need_hit run).trans look.symm
    exact (view_bank e _ mem).trans (e.unchanged (stable _ (List.mem_cons_of_mem _ mem) same)).symm
  have writes : ("沟通",E.cond deny (Casting.f "沟通") Friendly.contacts) ∈ n.node.effect.patch := by
    rw [shape.2.2.1];exact List.mem_iff_getElem?.mpr ⟨2,rfl⟩
  obtain ⟨_,run,look⟩ := simple_lookup e.run e.bound shape.2.1 writes
  rw [Death.eval_cond yes,if_neg (by decide)] at run
  obtain ⟨_,hit,ty⟩ := state_read reach (key:="沟通") (pt:=0) (t:=seqT cardT) (by decide +kernel)
  obtain ⟨vs,rfl,_⟩ := typed_many ty
  cases Option.some.inj (hit.symm.trans look)
  exact ⟨vs,run,look⟩

end Joint.ModuleSupport.Letters
