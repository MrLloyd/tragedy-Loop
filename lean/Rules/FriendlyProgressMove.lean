import Rules.FriendlyProgressRoute
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def slot (i : Nat) : Node :=
  Friendly.nodes.getD i (Flow.std "" 0 [] Flow.silent [])
def named (k : String) := program.nodes.filter (·.key == k)

def reaches (k : String) (r : E × Machine.Exit) :=
  target r.2 == .jump k || target r.2 == .nested
def incoming (k : String) := program.nodes.filter (fun n => n.effect.exits.any (reaches k))

theorem points_to {lib snap env tail out k}
    (run : Machine.transfer lib snap env tail out = .ok (pcAt k)) :
    target out = .jump k ∨ target out = .nested := by
  match out with
  | .push (.unit ⟨a,[]⟩) => cases run; exact .inl rfl
  | .endGame _ =>
    rw [Machine.transfer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨seats,_,run⟩ := ok_bind run
    cases seats <;> cases run
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => exact .inr rfl

theorem entry_predecessor {s u l k} (edge : step program s l = .ok u) (pc : u.pc = pcAt k) :
    ∃ n, n.node ∈ incoming k ∧ normalize program s = .ok (some n) ∧ execute program s n l = .ok u := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨g,out,env,hit,branch⟩ := exit_used run
  rw [pc] at branch
  refine ⟨n,List.mem_filter.mpr ⟨mem,List.any_eq_true.mpr ⟨(g,out),hit,?_⟩⟩,norm,run⟩
  simpa [reaches] using points_to branch

theorem issued : incoming "友好提交" = [slot 5] := by rfl

def short (lib : Library) (s : Snapshot) (env : Row) (x : E) :=
  ∀ xs, eval lib s env x = .ok (.many .seq Deal.locT xs) → xs.length ≤ 1

theorem short_if {lib s env g x y}
    (a : short lib s env x) (b : short lib s env y) : short lib s env (.cond g x y) := by
  intro xs run
  rw [eval.eq_6] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  split at run <;> try contradiction
  split at run
  · exact a _ run
  · exact b _ run

theorem short_one {lib s env x} : short lib s env (Flow.grantOne x) := by
  intro xs run
  rw [Flow.grantOne,E.one,eval.eq_4] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  simp [Unary.apply] at run
  rw [←run.2]; simp

theorem short_none {lib s env} : short lib s env (.empty .seq Deal.locT) := by
  intro xs run
  rw [E.empty,eval.eq_1] at run
  cases run
  exact Nat.zero_le _

theorem move_site : locate "G7.移动" program.library =
    some (pureDef "G7.移动" (seqT Deal.locT) movement,rest program.library "G7.移动") := by rfl

theorem move_limit (s env) : short program.library s env (expr "G7.移动") := by
  intro xs run
  obtain ⟨v,_,h⟩ := extracted move_site run
  have bound : short (rest program.library "G7.移动") s [("_单位",v)] movement :=
    short_if short_one (short_if short_one short_none)
  exact bound _ h

theorem initial_pc {c first} (init : Flow.beginGame program Round.extra c = .ok first) :
    first.pc = pcAt "首队长" := by
  unfold Flow.beginGame at init
  obtain ⟨_,_,init⟩ := ok_bind init
  obtain ⟨_,_,init⟩ := ok_bind init
  obtain ⟨_,_,init⟩ := ok_bind init
  cases init
  rfl

theorem consistent_moves {c first s} (_verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first) (reachable : Reach program first s)
    (pc : s.pc = pcAt "友好提交") :
    ∀ xs, s.now.lookup "moves" = some (.many .seq Deal.locT xs) → Deal.Evidence.Consistent xs := by
  cases reachable with
  | initial =>
    rw [initial_pc init] at pc
    exact False.elim ((by decide : pcAt "首队长" ≠ pcAt "友好提交") pc)
  | extend prior edge =>
    obtain ⟨n,mem,norm,run⟩ := entry_predecessor edge pc
    rw [issued,List.mem_singleton] at mem
    obtain ⟨env,_,bound,_⟩ := executed_event run
    have w : ("moves",expr "G7.移动") ∈ n.node.effect.patch := by
      rw [mem]
      exact List.mem_iff_getElem?.mpr ⟨4,rfl⟩
    obtain ⟨_,_,v,_,_,e,found⟩ := commit_lookup run bound w
    intro xs slot
    rw [found] at slot
    rw [Option.some.inj slot] at e
    have len := move_limit _ _ _ e
    intro a b c u v
    cases xs with
    | nil => exact False.elim (List.not_mem_nil u)
    | cons x xs =>
      have e : xs = [] := by simpa using len
      subst xs
      exact (V.pair.inj ((List.mem_singleton.mp u).trans (List.mem_singleton.mp v).symm)).2

end Rule.Friendly.Evidence
