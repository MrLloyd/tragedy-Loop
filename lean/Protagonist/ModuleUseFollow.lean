import Protagonist.ModuleUseDirect

/-! 无移动的 202 请求不会引起从者的真实跟随。直接位置、起点和资格
    使用同一冻结盘，不因保护表的大小推断存在移动。 -/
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


open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger
variable {p : Panel} {r : Row} {xs : List V}

theorem immobile (b : Board seed g d r p snap)
    (seen : r.lookup "loc" = some (.many .seq locT xs))
    (input : eval lib snap env (v "直接移位") = .ok (.many .seq locT xs))
    {x} (player : eval lib snap env (v "被跟随") = .ok x)
    (changed : eval lib snap env (neg (lookup "实移" (v "直接移位") (v "被跟随")
      (atArea (v "被跟随"))) (atArea (v "被跟随"))) = .ok (.b true)) : False := by
  have no := unnot changed
  rw [E.eq,eval.eq_5] at no
  obtain ⟨u,check,no⟩ := ok_bind no
  obtain ⟨z,here,res⟩ := ok_bind no
  obtain ⟨_,read,typed⟩ := b.full "loc" _ rfl
  cases Option.some.inj (read.symm.trans seen)
  obtain ⟨_,eq,all⟩ := typed_many typed
  cases eq
  obtain ⟨ys,e,_⟩ := Real.pairs all
  rw [e] at input
  have only : ∀ y, (x,y) ∈ ys → y = z := by
    intro y pos
    have actual : x.pair y ∈ xs := by rw [e]; exact List.mem_map_of_mem (f:=encodeRow) pos
    obtain ⟨a,val⟩ := rows_here b seen _ actual
    cases val
    have read := b.region (k:="实区") (by decide) (by decide) player
    exact Except.ok.inj (read.symm.trans here)
  have hit := lookup_selected (k:="实移") input here (by decide) player (by decide) (.inr rfl) only
  cases Except.ok.inj (hit.symm.trans check)
  simp [Binary.apply] at res

def directFollow := Rule.Progress.after Round.program.library "G2.跟随"
def followBody := Formula.mk "G2.跟随" "直接" (seqT locT) (seqT (.opt cardT)) (Deal.follow (v "直接"))

theorem no_follower (b : Board seed g d r p snap)
    (seen : r.lookup "loc" = some (.many .seq locT xs))
    (moves : snap.now.lookup "moves" = some (.many .seq locT []))
    (run : eval Round.program.library snap env Round.following = .ok raw) :
    raw = .many .seq (.opt cardT) [.null cardT] := by
  have site : locate "G2.跟随" Round.program.library = some (followBody,directFollow) := rfl
  obtain ⟨_,args,body⟩ := extracted site run
  rw [field_now moves] at args;cases args
  change eval directFollow snap [("直接",.many .seq locT [])] (Deal.follow (v "直接")) = _ at body
  rcases Rule.Progress.or_cond body with ⟨_,start⟩|⟨off,_⟩
  · rw [eval.eq_7] at start
    obtain ⟨_,first,then_⟩ := ok_bind start
    have site' : locate "G2.直接" directFollow = some (Position.direct,Position.directLib) := rfl
    obtain ⟨_,source,dir⟩ := extracted site' first
    rw [v,eval.eq_2] at source
    cases source
    rw [direct_stays b seen dir,eval.eq_7] at then_
    obtain ⟨_,opts,last⟩ := ok_bind then_
    obtain ⟨_,_,ys,_,rfl,_,get⟩ := flat_trace opts
    have empty : ys = [] := by
      cases ys with
      | nil => rfl
      | cons y ys =>
        obtain ⟨x,_,_,⟨_,_,_,exec⟩,mem⟩ := get y (List.mem_cons_self ..)
        rcases Rule.Progress.or_cond exec with ⟨on,_⟩|⟨_,none⟩
        · exact False.elim (immobile b seen (by rw [v,eval.eq_2];rfl)
            (x:=x) (by rw [v,eval.eq_2];rfl) (and_yes on).2)
        rw [E.empty,eval.eq_1] at none
        cases none;contradiction
    subst ys
    simp only [E.one,E.empty,E.eq,E.size,Rule.Casting.empty,E.n,eval.eq_6,eval.eq_5,eval.eq_4,
      eval.eq_1,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure] at last
    rw [if_pos (by simp)] at last
    cases last
    rfl
  · rw [Deal.compatible,allOf,eval.eq_8,v,eval.eq_2,E.b,eval.eq_1] at off
    cases off

end Joint.ModuleSupport.Notice.Use
