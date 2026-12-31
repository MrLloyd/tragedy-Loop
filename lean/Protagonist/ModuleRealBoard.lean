import Protagonist.ModuleVariety

namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Death Delta
variable {p : Panel} {r : Row} {lib : Library} {env : Row}

theorem pairs {xs : List V} (ok : Elements xs locT) :
    ∃ ys : List (V × V), xs = ys.map encodeRow ∧
      ∀ y ∈ ys, ∃ a z, y = (V.key "卡" a,V.key "区域" z) := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨_,_,rfl,ty,zone⟩ := typed_pair (ok x (List.mem_cons_self ..))
    obtain ⟨a,rfl⟩ := typed_key ty
    obtain ⟨z,rfl⟩ := typed_key zone
    obtain ⟨ys,rfl,all⟩ := ih fun y m => ok _ (List.mem_cons_of_mem _ m)
    refine ⟨(_,_)::ys,rfl,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|rest
    · exact ⟨a,z,rfl⟩
    · exact all _ rest

theorem Board.location (b : Board s g d r p snap)
    (name : env.lookup "当前对象" = some (.key "卡" a)) :
    eval lib snap env (Deal.lookup "查所在" (f "loc") (v "当前对象") (area "候场")) =
      .ok (.key "区域" (p.zone a)) := by
  obtain ⟨_,get,ty⟩ := b.full "loc" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many ty
  obtain ⟨ys,rfl,known⟩ := pairs all
  have showAt (z) : p.places.lookup a = some z ↔ (V.key "卡" a,V.key "区域" z) ∈ ys := by
    rw [b.sites.places,Plot.ShownAt,b.shown,Invariant.items,get]
    simp only [List.mem_map,encodeRow,V.pair.injEq]
    constructor
    · rintro ⟨⟨x,y⟩,m,rfl,rfl⟩
      exact m
    · exact fun m => ⟨_,m,rfl,rfl⟩
  have arg : eval lib snap env (v "当前对象") = .ok (.key "卡" a) := by rw [v,eval.eq_2,name];rfl
  have deflt : eval lib snap env (area "候场") = .ok (.key "区域" "候场") := by rw [area,E.key,eval.eq_1];rfl
  apply lookup_selected (field_now (b.loc.trans get)) deflt (by decide) arg (by decide)
  · cases pos : p.places.lookup a with
    | some z => left;rw [Panel.zone,pos];exact (showAt _).mp pos
    | none => right;rw [Panel.zone,pos];rfl
  · intro y m
    obtain ⟨n,z,eq⟩ := known _ m
    have found := (Prod.mk.inj eq).2
    subst y
    rw [Panel.zone,(showAt z).mpr m]
    rfl

theorem Board.gone (b : Board s g d r p snap)
    (name : env.lookup "当前对象" = some (.key "卡" a)) :
    eval lib snap env ((f "dead").has (v "当前对象")) = .ok (.b (p.dead.contains a)) := by
  obtain ⟨_,get,ty⟩ := b.full "dead" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many ty
  have arg : eval lib snap env (v "当前对象") = .ok (.key "卡" a) := by rw [v,eval.eq_2,name];rfl
  rw [E.has,eval_at_bin _ (field_now (b.dead.trans get)) arg]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,List.contains_iff_mem,b.sites.dead,Invariant.items,get]

theorem Board.living (b : Board s g d r p snap)
    (name : env.lookup "当前对象" = some (.key "卡" a)) :
    eval lib snap env (liveAt (f "loc") (f "dead") (v "当前对象")) = .ok (.b (p.live a)) := by
  have valid : eval lib snap env (no ((f "dead").has (v "当前对象"))) = .ok (.b (!p.dead.contains a)) :=
    eval_at_un .not (b.gone name)
  have zones : eval lib snap env (klist "区域" ("远方"::boardNames)) =
      .ok (.many .seq areaT (("远方"::boardNames).map (V.key "区域"))) := by
    rw [klist,eval.eq_1];rfl
  rw [liveAt,both,eval_cond valid,Panel.live]
  split
  · rename_i yes
    rw [E.has,eval_at_bin _ zones (b.location name),yes,Bool.true_and]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp [Make.boards,boardNames]
  · rename_i no
    rw [Bool.eq_false_iff.mpr no,Bool.false_and,E.b,eval.eq_1];rfl

def boardKeys := roleKeys ++ ["x","tokens","loc","dead"]

theorem board_at (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) {j : String}
    (pc : t.pc = pcAt j) (later : j ∉ beforeReset) (settled : j ∉ Plot.awaySites)
    {seat : String} (auth : seat ∈ who)
    (read : ∀ k ∈ boardKeys, snap.now.lookup k = t.now.lookup k) :
    Board s g d t.now (Received t seat) snap := by
  refine ⟨table_at dec init reach pc later auth (fun k m => read k (List.mem_append_left _ m)),
    ?_,Ledger.reachable_stock init.1 reach,read _ (by decide),
    Sites.reachable init.1 reach auth (intact_origin dec init),read _ (by decide),read _ (by decide),?_⟩
  · rw [read "x" (by decide)]
    exact configured dec init reach (k := "x") (by decide)
  · have blank := (Plot.settled_reach Invariant.installed_verify init.1 reach).2.resolve_right
      (by rw [Plot.atSome_iff pc];exact settled)
    simp [Plot.shown,Invariant.items,blank]

end Joint.ModuleSupport.Real
