import Protagonist.ModuleUseClaim

/-! 同身份公开名单按实际生者与复制后当前身份核对，忽略名单排序但保留完整成员。 -/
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

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
variable {v : Joint.View} {after : State}

theorem mimic (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "同身份") :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  have pos := read.pos
  rw [kind] at pos
  have point := beq_iff_eq.mp (show (_ == 203) = true from pos)
  obtain ⟨pc,rfl⟩ := at_203 init.1 read.prev read.norm read.origin point
  have b := Real.board_at dec init read.prev pc (by decide) (by decide) seat (all_visible s)
  have name := read.name.trans kind
  rcases from_active read.origin point read.inside (.inr (.inl name)) with
    ⟨_,bad,_⟩|⟨act,_,_,out,decoded⟩|⟨_,bad,_⟩
  · rw [name] at bad;contradiction
  case intro.inr.inr.intro.intro => rw [name] at bad;contradiction
  obtain ⟨_,_,_,stamp,req⟩ := explicit_use init.1 read.prev pc act
  have owner : Real.host "模仿犯" ∈ g.names := Grant.actor dec init req (by decide)
  obtain ⟨names,same,chosen⟩ := same_people b dec init read.prev stamp owner
  rw [same] at out
  cases out
  have eq : names = m.args :=
    (List.map_inj_right (fun _ _ h => (V.key.inj h).2)).mp (decode_words decoded)
  have postSeen := Reach.extend read.prev (edge_iff.mpr ⟨n,read.norm,read.lab,read.execute⟩)
  have stock := Supplies.reachable init.1 postSeen seat (intact_origin dec init)
  have sites := Sites.reachable init.1 postSeen seat (intact_origin dec init)
  obtain ⟨moves,due⟩ := submitted_at init.1 read.prev read.norm read.origin point read.execute
    stamp (by decide) b.sync stock
  have fixed := fixed_fields init read.prev read.norm read.origin point read.execute b moves (by decide) stamp
  have still := due.change.resolve_right (fun h => by have := h.1;contradiction)
  have nd : u.prior.living.Nodup := by
    rcases prior_side dec init seat read with eq|eq <;> rw [eq]
    · exact List.Pairwise.filter _ b.sites.placeKeys
    · exact List.Pairwise.filter _ sites.placeKeys
  have agrees (a : String) (valid : a ∈ characterNames) :
      (exactScope seed g d).current u.prior a (Real.slot g d a) =
      (exactScope seed g d).current (Received s v.seat) a (Real.slot g d a) := by
    rcases prior_side dec init seat read with eq|eq <;> rw [eq]
    exact fixed.current b.sync stock b.sites sites b.stock (reachable_stock init.1 postSeen)
      _ _ (by simp only [Panel.uneasy,still a valid]) (fun _ => still a valid)
  rw [Origins.IdentityOK,← read.args,name,← eq]
  intro a here
  have ne : a ≠ "模仿犯" := fun e => nd.not_mem_erase (e ▸ here)
  have before := List.mem_of_mem_erase here
  have alive : a ∈ (Received s v.seat).living := by
    rcases prior_side dec init seat read with eq|eq <;> rw [eq] at before
    · exact before
    · exact (fixed.source b.sites sites).2.2.mp before
  have actual := (b.sites.listed dec init read.prev).active alive
  refine ⟨_,_,by rw [Origins.slot_one b.cast owner];rfl,
    by rw [Origins.slot_one b.cast actual];rfl,?_⟩
  rw [agrees _ (by decide),agrees _ (Real.listed dec init actual)]
  apply Bool.eq_iff_iff.mpr
  change sameRole seed g d (Received s v.seat) a = true ↔
    (names.mergeSort (fun a b => decide (a ≤ b))).contains a = true
  rw [List.contains_iff_mem,List.mem_mergeSort,chosen]
  exact ⟨fun x => ⟨alive,ne,x⟩,fun x => x.2.2⟩

end Joint.ModuleSupport.Notice.Use
