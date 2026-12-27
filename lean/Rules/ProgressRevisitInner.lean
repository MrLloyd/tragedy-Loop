import Rules.ProgressRevisitDebit

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem relay_closed {s x} :
    eval program.library s [("输入",x)] (offeredRows asDelegate) =
    eval program.library s [] (offeredRows asDelegate) := by
  simp only [offeredRows,asDelegate,actorSeat,chooser,asCard,typed,entities,asIndex,
    E.pair,E.eq,param,argAt,params,Casting.get,nth,E.n,E.second,active,emptyUse,card,area,args0,
    Deal.text,v,seat,txt,E.key,E.empty,E.b,f,eval.eq_1,eval.eq_2,eval.eq_3,eval.eq_4,
    eval.eq_5,eval.eq_6,eval.eq_8,eval.eq_9,List.lookup_cons]
  rfl

theorem labelled_inner {s x output}
    (menu : eval program.library s [] visibleMenu = .ok output)
    (seen : Has x output) :
    ∃ rows payload, eval program.library s [] (offeredRows asDelegate) = .ok rows ∧
      Has (.pair x payload) rows := by
  obtain ⟨_,_,_,src,eq,_,back⟩ := flat_trace menu
  obtain ⟨_,_,_,e,mem⟩ := seen
  rw [eq] at e
  cases e
  obtain ⟨key,member,_,⟨_,_,_,single⟩,h⟩ := back _ mem
  have got := Agree.one_run single (show Has x _ from ⟨_,_,_,rfl,h⟩)
  rw [E.first,eval.eq_4] at got
  obtain ⟨_,a,b⟩ := ok_bind got
  simp [v,eval.eq_2,List.lookup_cons,need] at a
  cases a
  cases key <;> try contradiction
  cases b
  exact ⟨_,_,src,_,_,_,rfl,member⟩

theorem relay_from_offer {s x rows payload output}
    (menu : eval program.library s [] (offeredRows asDelegate) = .ok rows)
    (seen : Has (.pair x payload) rows)
    (used : eval program.library s [("输入",x)] relay = .ok output) :
    Has (.pair x output) rows := by
  rw [relay,declaredUse,Deal.lookup,eval.eq_8,relay_closed,menu] at used
  obtain ⟨kind,ty,xs,rfl,mem⟩ := seen
  cases kind <;> try contradiction
  change (eval program.library s [("输入",x)] emptyUse >>= xs.foldlM (moveLookup program.library s [("输入",x)])) =
    .ok output at used
  obtain ⟨_,_,fold⟩ := ok_bind used
  exact ⟨_,_,_,rfl,lookup_label (lib := program.library) (s := s)
    (fun _ p => p) (.inr ⟨payload,mem⟩) fold⟩

theorem inner_granted {s m l}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (grantOuter : Granted s s)
    (src : s.pc = pcAt "妹妹内调") (edge : step program s l = .ok m) :
    Granted s m ∧ ∃ v, m.now.lookup "outerUse" = some (.just v) := by
  have row : Rule.Progress.rows "妹妹内调" = [slot 10] := rfl
  have card : (slot 10).offer = .select ownerGroup visibleMenu := rfl
  obtain ⟨n,x,u,node,env,tail,exec,bind,menu,has⟩ :=
    Rule.Progress.selected_at verified full src edge row card
  obtain ⟨rows,payload,ran,seen⟩ := labelled_inner menu has
  have pre : n.node.effect.pre = [] := by rw [node]; rfl
  have write : ("activeUse",E.un .just relay) ∈ n.node.effect.patch := by
    rw [node]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  have outer : ("outerUse",f "activeUse") ∈ n.node.effect.patch := by
    rw [node]; exact List.mem_iff_getElem?.mpr ⟨0,rfl⟩
  obtain ⟨_,ev,look⟩ := simple_lookup exec bind pre write
  rw [node,env,List.append_nil,eval.eq_4] at ev
  obtain ⟨_,selected,placed⟩ := ok_bind ev
  cases placed
  have issued := relay_from_offer ran seen selected
  obtain ⟨arg,query,off⟩ := extracted offer_site ran
  obtain ⟨p,key,data,owner,_,held⟩ := grantOuter
  obtain ⟨_,_,rfl,used,_⟩ := joined query
  change eval program.library (atPoint s 205) [] actorSeat = _ at used
  rw [owner_at (s := s) (pt := 205) verified full owner (by decide +kernel) (by decide +kernel)] at used
  cases used
  constructor
  · have keys : ["loop","day","phase","friendUses"].all
        (fun k => (grant program.schema 205 .now k).isSome) := by decide +kernel
    refine opportunity verified full owner (snap := atPoint s 205) ?_ off issued look
    intro k mem
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp keys k mem)
    exact visible_lookup read _
  · obtain ⟨_,old,put⟩ := simple_lookup exec bind pre outer
    have vis : grant program.schema n.node.point .now "activeUse" = some (.opt useT) := by
      rw [node]; decide +kernel
    rw [field_now ((visible_lookup vis _).trans held)] at old
    cases old
    exact ⟨_,put⟩

end Rule.Friendly.Evidence.Gift
