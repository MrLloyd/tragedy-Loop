import Protagonist.ModuleUseRole

/-! 无直接移动时，公开位置表的每一项保持。G2 仍逐项检查禁入，
    两条结果分支都等于原区。 -/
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

theorem fixed_rows {src body name t}
    (read : eval lib snap env src = .ok (.many .seq t xs))
    (run : eval lib snap env (collect name src locT body) = .ok raw)
    (one : ∀ a ∈ xs, ∀ vs b,
      eval lib snap ((name,a)::("累计." ++ name,V.many .seq locT vs)::env) body = .ok b → a = b) :
    raw = .many .seq locT xs := by
  obtain ⟨_,_,_,_,rfl,_⟩ := flat_trace run
  have all := collected (R:=Eq) run read one
  congr 1
  suffices eq : ∀ {xs ys}, Along Eq xs ys → ys = xs from eq all
  intro a c pair
  induction pair with
  | nil => rfl
  | cons h _ ih => rw [h,ih]

theorem rows_here (b : Board seed g d r p snap)
    (seen : r.lookup "loc" = some (.many .seq locT xs)) :
    ∀ y ∈ xs, ∃ a, y = V.pair (.key "卡" a) (.key "区域" (p.zone a)) := by
  intro y mem
  obtain ⟨_,val,typ⟩ := b.full "loc" _ rfl
  cases Option.some.inj (val.symm.trans seen)
  obtain ⟨ys,eq,all⟩ := typed_many typ
  cases eq
  obtain ⟨_,_,rfl,who,area⟩ := typed_pair (all y mem)
  obtain ⟨a,rfl⟩ := typed_key who
  obtain ⟨z,rfl⟩ := typed_key area
  have pos : Joint.Plot.ShownAt r a z := by
    rw [Joint.Plot.ShownAt,b.shown,Invariant.items,seen]
    exact mem
  refine ⟨a,?_⟩
  rw [Panel.zone,(b.sites.places _ _).mpr pos]
  rfl

theorem direct_stays (b : Board seed g d r p snap)
    (seen : r.lookup "loc" = some (.many .seq locT xs))
    (run : eval lib snap [("直接",.many .seq locT [])] (directMove (v "直接")) = .ok raw) :
    raw = .many .seq locT xs := by
  refine fixed_rows (field_now (b.loc.trans seen)) run ?_
  intro y m vs z h
  obtain ⟨a,rfl⟩ := rows_here b seen y m
  obtain ⟨_,_,who,dest,rfl⟩ := Agree.pair_run h
  rw [E.first,v,eval.eq_4,eval.eq_2] at who
  cases who
  rw [Deal.permitted,eval.eq_7] at dest
  obtain ⟨_,read,tail⟩ := ok_bind dest
  simp only [Deal.lookup,eval.eq_8,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,
    E.second,eval.eq_4,need,Bind.bind,Except.bind] at read
  cases read
  rcases Rule.Progress.or_cond tail with ⟨_,yes⟩|⟨_,no⟩
  · rw [v,eval.eq_2] at yes
    cases yes
    rfl
  have pos := b.region (k:="实区") (a:=a) (x:=(v "位置项").first) (lib:=lib)
    (env:=("目的",V.key "区域" (p.zone a)) ::
      ("位置项",V.pair (.key "卡" a) (.key "区域" (p.zone a))) ::
      ("累计." ++ "位置项",V.many .seq locT vs)::[("直接",.many .seq locT [])])
    (by decide) (by decide) (by rw [E.first,v,eval.eq_4,eval.eq_2];rfl)
  rw [atArea,pos] at no
  cases no
  rfl

end Joint.ModuleSupport.Notice.Use
