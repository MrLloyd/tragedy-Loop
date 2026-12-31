import Protagonist.ModulePlacedKeys

/-! F4 中放置列只读暗置、明置两类牌区。后手刚落牌时仍在暗置区，
    其余牌区即使有重名实物，也不能产生同键的暗置公示。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Zone Joint.Plot Origin
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

theorem placed_part (w : Rule.View) :
    partFor w "放置" ((panelParts w)[9]'(by exact (by decide : 9 < 13))) :=
  part_index (i:=9) w (by decide) (by decide +kernel)

def placed_body :=
  let z := v "牌"
  let zoneK := z.second.first
  let place := text (get z.second.second (pos "无位置"))
  let owner := text z.first.first
  let face := text z.first.second.first
  let hidden := zoneK.eq (zone "暗置")
  let used := zoneK.eq (zone "已用")
  ((either hidden (zoneK.eq (zone "明置"))).cond
    (History.cell [txt "放置", owner, place] [hidden.cond (txt "背") face])
    ((either used (zoneK.eq (zone "除外"))).cond
      (History.cell [used.cond (txt "已用") (txt "除外"), owner, face] [txt "1"])
      (E.empty .seq History.rowT)))

def panel_zone (a : Token) : Grid :=
  if a.spot = "暗置" ∨ a.spot = "明置" then
    [(["放置",a.owner,a.whereAt.getD "无位置"],[if a.spot = "暗置" then "背" else a.face])]
  else if a.spot = "已用" ∨ a.spot = "除外" then
    [([if a.spot = "已用" then "已用" else "除外",a.owner,a.face],["1"])]
  else []

theorem zone_read (lib snap prev env) (a : Token) :
    physical a.value → eval lib snap (("牌",a.value)::("累计." ++ "牌",prev)::env) placed_body =
      .ok (table (panel_zone a)) := by
  obtain ⟨owner,face,n,spot,loc⟩ := a
  intro real
  have listed : spot ∈ ["手中","库存","已用","除外","暗置","明置"] := by
    rcases real with ⟨id,current,eq,known⟩|⟨id,z,eq⟩|⟨id,z,eq⟩
    · have same : spot = current := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
      subst current
      exact List.mem_append_left ["暗置","明置"] known
    · have same : spot = "暗置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
      rw [same];decide
    · have same : spot = "明置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
      rw [same];decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases loc
  all_goals
    simp [placed_body,panel_zone,Token.value,Token.id,Token.location,
      E.first,E.second,History.cell,fields,E.empty,E.one,E.pair,E.cat,E.n,E.eq,txt,
      E.key,v,text,pos,Casting.get,either,E.b,zone,eval,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Unary.apply,Binary.apply,arrange,V.pack,table,cell,words]
    repeat' constructor


theorem place_cells {snap w xs tokens} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs)
    (held : (side snap w).lookup "zones" = some (.many .seq entryT (List.map Token.value tokens)))
    (phys : ∀ x ∈ tokens.map Token.value, physical x) :
    ∀ (k u : Coord), k.head? = some "放置" →
      ((k,u) ∈ xs ↔ ∃ a ∈ tokens, (k,u) ∈ panel_zone a) := by
  obtain ⟨lib,out,stage,data⟩ := at_part display (placed_part w)
  change eval lib (Rule.Source.view snap) unitEnv
    (flat "牌" (.field w "zones") History.rowT placed_body) = .ok out at stage
  have src := panel_field avail
    (show grant Round.program.schema 310 w "zones" = some (seqT entryT) by
      cases w <;> first | contradiction | decide +kernel) held lib
  intro k u header
  rw [data _ _ header]
  constructor
  · intro hit
    obtain ⟨_,_,prev,_,query,member,part,result⟩ := Rule.Ledger.Power.flat_member stage hit
    rw [src] at query
    cases query
    obtain ⟨_,_,_,eq,m⟩ := member
    cases eq
    obtain ⟨a,seen,rfl⟩ := List.mem_map.mp m
    rw [zone_read _ _ _ _ a (phys _ (List.mem_map_of_mem seen))] at part
    cases part
    exact ⟨a,seen,cell_member.mp result⟩
  · rintro ⟨a,m,listed⟩
    refine flat_has stage src (item:=a.value) ?_ (List.mem_map_of_mem m)
    intro prev next row
    rw [zone_read _ _ _ _ _ (phys _ (List.mem_map_of_mem m))] at row
    cases row
    exact cell_member.mpr listed

def laid (r : List V) (p z : String) :=
  ∃ id, Invariant.key id = V.key "席" p ∧ flatCard id (.key "位置" z) "暗置" ∈ r

theorem dark_cells {tokens : List Token}
    (phys : ∀ x ∈ tokens.map Token.value, physical x)
    (dark : Dark (tokens.map Token.value)) (k u : Coord) (header : k.head? = some "放置") :
    (∃ a ∈ tokens, (k,u) ∈ panel_zone a) ↔
    ∃ p z, k = ["放置",p,z] ∧ u = ["背"] ∧ laid (tokens.map Token.value) p z := by
  constructor
  · rintro ⟨a,m,hit⟩
    have good := phys _ (List.mem_map_of_mem (f:=Token.value) m)
    rcases good with ⟨id,spot,eq,known⟩|⟨id,z,eq⟩|⟨id,z,eq⟩
    · have same : a.spot = spot := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
      subst spot
      simp only [List.mem_cons,List.not_mem_nil,or_false] at known
      rcases known with h|h|h|h <;> simp [panel_zone,h] at hit
      all_goals simp only [hit.1,List.head?_cons,Option.some.injEq] at header; exact False.elim ((by decide : _ ≠ _) header)
    · have same : a.spot = "暗置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
      have whereAt : a.location = .just z := (V.pair.inj (V.pair.inj eq).2).2
      cases e : a.whereAt with
      | none => rw [Token.location,e] at whereAt;contradiction
      | some place =>
        simp [panel_zone,same,e] at hit
        refine ⟨_,_,hit.1,hit.2,a.id,rfl,List.mem_map.mpr ⟨a,m,?_⟩⟩
        rw [Token.value,Token.location,same,e];rfl
    · have bad := dark _ _ _ (eq ▸ List.mem_map_of_mem (f:=Token.value) m)
      contradiction
  · rintro ⟨p,z,rfl,rfl,id,owner,raw⟩
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp raw
    have same : a.spot = "暗置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
    have place : a.location = .just (.key "位置" z) := (V.pair.inj (V.pair.inj eq).2).2
    have holder : a.owner = p := (V.key.inj ((congrArg Invariant.key (V.pair.inj eq).1).trans owner)).2
    cases e : a.whereAt <;> simp [Token.location,e] at place
    refine ⟨a,mem,?_⟩
    simp [panel_zone,same,e,place,holder]


def LaidGrid (r : Row) (xs : Grid) :=
  ∀ k u : Coord, k.head? = some "放置" →
    ((k,u) ∈ xs ↔ ∃ p z, k = ["放置",p,z] ∧ u = ["背"] ∧ laid (Invariant.items r "zones") p z)

theorem before_reveal {j first s snap w xs}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s)
    (dark : Dark (Invariant.items s.now "zones"))
    (avail : w ≠ Rule.View.past) (display : Display snap w xs)
    (same : side snap w = s.now) : LaidGrid s.now xs := by
  obtain ⟨tokens,held⟩ := actual_zones zones_layout (Invariant.reachable_layout init reach).1
  obtain ⟨_,_,_,phys⟩ := reachable_kit init reach
  have actual : (side snap w).lookup "zones" = some (.many .seq entryT (tokens.map Token.value)) :=
    same.symm ▸ (show s.now.lookup "zones" = _ from held)
  unfold LaidGrid
  rw [read_zone held] at dark phys ⊢
  intro k u head
  exact (place_cells avail display actual phys k u head).trans (dark_cells phys dark k u head)

theorem LaidGrid.arity {r xs} (h : LaidGrid r xs) : headed xs "放置" 3 := by
  intro k u m head
  obtain ⟨_,_,rfl,_⟩ := (h _ _ head).mp m
  rfl

theorem LaidGrid.back {r xs} (h : LaidGrid r xs) (a : String) :
    value xs ["放置","J",a] = ["背"] ↔ laid (Invariant.items r "zones") "J" a := by
  constructor
  · intro eq
    obtain ⟨_,_,e,_,raw⟩ := (h _ _ rfl).mp (value_to_mem eq (by decide))
    cases e
    exact raw
  · intro raw
    exact value_of ((h _ _ rfl).mpr ⟨_,_,rfl,rfl,raw⟩) (fun _ m => by
      obtain ⟨_,_,_,eq,_⟩ := (h _ _ rfl).mp m
      exact eq)

theorem laid_after {xs ys left right places}
    (clean : Zone.Clear (xs.map Token.value))
    (choice : Zone.Choice xs "J" left right places)
    (move : Along (SentRow left right) (xs.map Token.value) ys)
    (z : String) : laid ys "J" z ↔ V.key "位置" z ∈ right := by
  constructor
  · rintro ⟨id,_,hit⟩
    exact ((sent_from move hit).resolve_left (clean _ _ _)).1.parts.2
  · intro m
    obtain ⟨i,atZ⟩ := List.mem_iff_getElem?.mp m
    have len : i < left.length := by rw [choice.same]; exact (List.getElem?_eq_some_iff.mp atZ).choose
    let c := left[i]
    have atC : left[i]? = some c := List.getElem?_eq_getElem len
    have found : c ∈ left := List.getElem_mem ..
    obtain ⟨_,inHand⟩ := card_in_hand (choice.cards found)
    obtain ⟨_,mem,_,_,_,e,rfl,sent⟩ := move.forward _ inHand
    cases e
    obtain ⟨place,⟨k,x,y⟩,rfl⟩ := sent.resolve_left (fun h => h.2 found)
    have eq := List.getElem?_inj len choice.fresh (atC.trans x.symm)
    subst k
    have same := Option.some.inj (y.symm.trans atZ)
    subst place
    exact ⟨_,beq_iff_eq.mp (picks_team choice found),mem⟩

end Joint.ModuleSupport.Delta
