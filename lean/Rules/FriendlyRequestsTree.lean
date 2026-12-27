import Rules.FriendlyRequestsMove

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def treeLabel (target kind : String) :=
  (word "能力").pair (.many .seq Casting.textT [word "御神木",word "移交",word "",word "御神木",
    word target,word kind])

theorem tree_row {s x ys}
    (scope : Scope s.now) (tokens : s.now.lookup "tokens" = some (cells ys))
    {out} (run : eval sixLib s unitEnv treeMenu = .ok out) (mem : Has x out) :
    ∃ target kind, V.key "卡" target ∈ Invariant.entities s.now ∧ kind ∈ kinds ∧
      0 < measure ("御神木",kind) ys ∧ x = treeLabel target kind := by
  unfold treeMenu at run
  obtain ⟨_,rows⟩ := yes_branch run mem
  obtain ⟨p,_,_,_,src,other,inner,inside⟩ := unpack rows mem
  have present := in_others (by exact ⟨_,_,rfl,rfl,rfl⟩) scope src other
  obtain ⟨a,_,rfl⟩ := scope.crew.listed _ present
  rw [collect] at inner
  obtain ⟨_,_,_,_,ready,known,wrote,row⟩ := unpack inner inside
  have good : ∀ env, eval sixLib s env (fromCard (card "御神木")) = .ok (.key "位置" "御神木") :=
    fun _ => card_value (by decide +kernel) (by rw [card,E.key,eval.eq_1]; rfl) (by decide)
  obtain ⟨k,kind,rfl,positive⟩ := present_moved (a := "御神木") (by decide +kernel)
    (fun _ _ => good _) tokens ready known
  have label := Agree.one_run wrote row
  simp only [act,fields,List.foldr_cons,List.foldr_nil,text,v,txt,E.key,E.empty,E.one,E.cat,
    E.pair,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1] at label
  exact ⟨a,k,present,kind,positive,(Except.ok.inj label).symm⟩

theorem tree_labelled {s x out}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (menu : eval program.library (atPoint s 200) [] (expr "G7.第六阶段") = .ok out)
    (mem : Has x out) (label : eval program.library (atPoint s 200) [("输入",x)] isTree = .ok (.b true)) :
    x ∈ (sample s).tree := by
  have initial : eval program.library (atPoint s 200) [] (.b true) = .ok (.b true) := by
    rw [E.b,eval.eq_1]; rfl
  have raw := apply_call raw_site initial (output := .many .seq optionT (sample s).raw)
    (real_sample verified full).values.1
  change eval program.library (atPoint s 200) [] (expr "G7.第六阶段") = _ at raw
  rw [raw] at menu
  cases menu
  obtain ⟨_,_,_,eq,present⟩ := mem
  cases eq
  simp only [Sample.raw,List.mem_cons,List.mem_append,List.mem_map] at present
  rcases present with rfl|tree|⟨x,yes,rfl⟩
  · simp [isTree,Flow.x,E.first,E.eq,txt,E.key,stopV,v,eval.eq_2,eval.eq_4,eval.eq_5,
      eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at label
  · exact tree
  · obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := row_tags verified full x yes
    rw [eq] at label
    simp [isTree,Flow.x,E.first,E.eq,txt,E.key,rendered,v,eval.eq_2,eval.eq_4,eval.eq_5,
      eval.eq_1,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at label

def treeArg (i : Nat) := argAt Flow.x.second i

theorem tree_moves {snap target kind ys z} {launch : Pool}
    (scope : Scope snap.now) (roster : Roster snap)
    (present : V.key "卡" target ∈ Invariant.entities snap.now)
    (kindOk : kind ∈ kinds)
    (increase : eval program.library snap [("输入",treeLabel target kind)]
      (tokenMove (asCard (treeArg 4)) (treeArg 5)) = .ok (cells ys))
    (decrease : eval program.library snap [("输入",treeLabel target kind)]
      (tokenMove (card "御神木") (treeArg 5)) = .ok (cells z))
    (bill : launch.plus = ys ∧ launch.minus = z)
    (positive : 0 < measure ("御神木",kind) launch.old) :
    Requests (Invariant.entityPlaces snap.now) launch := by
  let env : Row := [("输入",treeLabel target kind)]
  have p : eval program.library snap env (treeArg 4) = .ok (word target) := by
    simp only [treeArg,argAt,Casting.get,nth,Flow.x,v,E.n,E.second,txt,E.key,eval.eq_2,eval.eq_4,
      eval.eq_1,eval.eq_5];rfl
  have k : eval program.library snap env (treeArg 5) = .ok (word kind) := by
    simp only [treeArg,argAt,Casting.get,nth,Flow.x,v,E.n,E.second,txt,E.key,eval.eq_2,eval.eq_4,
      eval.eq_1,eval.eq_5];rfl
  have link : ListLink program.library := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩
  have pos := decoded_place link roster scope (by decide +kernel) (by decide +kernel) p present
  have gift := decode_token (by decide +kernel) k kindOk
  have tree : eval program.library snap env (fromCard (card "御神木")) = .ok (.key "位置" "御神木") :=
    card_value (by decide +kernel) (by rw [card,E.key,eval.eq_1];rfl) (by decide)
  refine moved (site_member present) kindOk positive ?_ ?_
  · rw [bill.1]
    change eval program.library snap env _ = _ at increase
    simp only [tokenMove,Stock.value,E.one,E.pair,E.n,eval.eq_4,eval.eq_5,eval.eq_1,pos,gift] at increase
    exact (Except.ok.inj increase).symm
  · rw [bill.2]
    change eval program.library snap env _ = _ at decrease
    simp only [tokenMove,Stock.value,E.one,E.pair,E.n,eval.eq_4,eval.eq_5,eval.eq_1,tree,gift] at decrease
    exact (Except.ok.inj decrease).symm

end Rule.Ledger.Friend
