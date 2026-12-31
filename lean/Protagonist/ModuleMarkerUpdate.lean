import Protagonist.ModuleMarkerGrid

namespace Joint.ModuleSupport.Markers
open Rule Rule.Space.Safety Rule.Space.Cost Rule.Machine Rule.Deal Rule.Deal.Evidence
  Rule.Casting Rule.Progress Joint.Plot Origin Delta
open Rule.Death (eval_at_bin eval_cond)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
variable {lib : Library} {snap : Snapshot} {w : Rule.View} {k : String}
  {xs ys : Grid} {ds cs : Coord}

theorem same_marker {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (old : headed xs "标志" 2) (new : headed ys "标志" 2)
    {r : Coord} (m : r ∈ changedRows xs ys ks) (h : r.take 2 = ["标志",k]) :
    r = canonRow (report ys ["标志",k]) := by
  obtain ⟨z,mem,_,rfl⟩ := changed_iff.mp m
  have a : (canonRow (report ys z)).head? = some "标志" := by
    have x := congrArg List.head? h
    rw [← show ["标志",k].head? = some "标志" from rfl,← x]
    cases (canonRow (report ys z)) <;> rfl
  rw [head_canon] at a
  have head : z.head? = some "标志" := by
    cases z
    · exact False.elim ((by decide : "=" ≠ "标志") (Option.some.inj a))
    · exact a
  have size : z.length = 2 := by
    obtain ⟨⟨a,b⟩,known,rfl⟩ := List.mem_map.mp ((keys z).mp mem)
    exact (List.mem_append.mp known).elim (fun n => old _ _ n head) (fun n => new _ _ n head)
  obtain _|⟨u,_|⟨v,_|⟨_,_⟩⟩⟩ := z <;> try simp at size
  have eq : u = "标志" := Option.some.inj head
  subst u
  have test : ["标志",v] = ["标志",k] := h
  rw [test]

def measure (k : String) (p : Panel) :=
  if k == "死亡" then p.deaths.length else p.contacts.length

theorem unaffected (s : Panel) (r : Coord) (valid : k = "死亡" ∨ k = "沟通")
    (apart : r.take 2 ≠ ["标志",k]) : measure k (s.write r) = measure k s := by
  revert apart
  refine cases_panel s r (fun line after => line.take 2 ≠ ["标志",k] →
    measure k after = measure k s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rcases valid with rfl|rfl
  all_goals intros; intro diff
  all_goals first | rfl | exact False.elim (diff rfl) | skip
  all_goals
    rename_i x ts
    cases ts with
    | nil => rfl
    | cons _ ys =>
      cases ys with
      | nil => rfl
      | cons _ zs => cases zs <;> rfl

theorem advance {ks : List Coord} {s : Panel}
    (keys : ∀ key, key ∈ ks ↔ key ∈ (xs ++ ys).map Prod.fst)
    (old : headed xs "标志" 2) (new : headed ys "标志" 2)
    (valid : k = "死亡" ∨ k = "沟通") (p : measure k s = count xs k) :
    measure k ((changedRows xs ys ks).foldl Panel.write s) = count ys k := by
  refine fold_cell (key:=["标志",k]) (goal:=canonRow (report ys ["标志",k]))
    (fun b => measure k b = count ys k)
    (fun b r apart eq => (unaffected b r valid apart).trans eq) ?_
    (fun _ m => same_marker keys old new m) _ ?_
  · intro b
    rcases valid with rfl|rfl <;> rfl
  by_cases eq : value xs ["标志",k] = value ys ["标志",k]
  · left; change measure k s = _; rw [p,count,count,eq]
  · exact Or.inr (changed_key keys eq)

structure Sync (w : Row) (p : Panel) : Prop where
  death : p.deaths.length = (Invariant.items w "死亡").length
  contact : p.contacts.length = (Invariant.items w "沟通").length

theorem Sync.next {p : Panel} {s t : Row} {ks}
    (old : Sync s p) (a : Recorded s xs) (b : Recorded t ys)
    (keys : ∀ key, key ∈ ks ↔ key ∈ (xs ++ ys).map Prod.fst) :
    Sync t ((changedRows xs ys ks).foldl Panel.write p) :=
  ⟨(advance (s:=p) (k:="死亡") keys a.size b.size (.inl rfl) (old.death.trans a.death.symm)).trans b.death,
   (advance (s:=p) (k:="沟通") keys a.size b.size (.inr rfl) (old.contact.trans a.contact.symm)).trans b.contact⟩

open SlotRelation CastStage Rule.Event.Evidence
variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {root t : State} {seat : String}

theorem sync_at (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (ll : s.m = "LL") (a : seat ∈ who) (path : Reach Round.program root t) :
    Sync t.now (Received t seat) := by
  have start : Stable (snapshot root) := by
    refine safe_start init.1 ?_
    intro r parsed
    rw [CastWire.decoded_row dec ((Casting.legal_iff _ _).mp parsed).1]
    exact listed_actual dec init
  have safe := intact_origin dec init
  induction path with
  | initial =>
    have empty : visible root seat = [] := by simp [visible,(Finale.initial_control init.1).1]
    have dx : root.now.lookup "死亡" = some (.many .seq cardT []) :=
      initial_field init.1 (by decide) (by decide +kernel) rfl
    have cx : root.now.lookup "沟通" = some (.many .seq cardT []) :=
      initial_field init.1 (by decide) (by decide +kernel) rfl
    rw [Received,empty]
    constructor <;> simp [Invariant.items,dx,cx]
  | @extend t u l reach edge ih =>
    obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
    obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
    obtain ⟨_,_,_,_,post,_,h⟩ := from_step init.1 reach norm lab sent
    obtain ⟨x,y,k,pre,tail,before,after,keys,q1,q2,eq⟩ := displayed h init.1 reach seat
    have next : post.now = u.now := (congrArg State.now (h.recorded ran)).symm
    have moved : visible u seat = visible t seat ++ col seat ms := by
      rw [h.recorded ran,visible_record];rfl
    have mode : ModuleLL post.now := by
      rw [next]
      have value := configured dec init (Reach.extend reach edge) (k:="m") (by decide)
      change u.now.lookup "m" = some (.key "模组" s.m) at value
      rw [ll] at value
      exact value
    have left := from_state init.1 start reach (by decide) before mode h.frozen.2.2.1
    have right := from_state init.1 start (Reach.extend reach edge) (by decide) after mode next
    have updated := ih.next left right keys
    have cx := safe reach norm lab h _ _ (by decide) before
    have cy := safe reach norm lab h _ _ (by decide) after
    rw [Received,moved,List.foldl_append,eq]
    rcases report_shape a (plain_intact keys cx cy) with ⟨nil,none⟩|⟨args,one,rows⟩
    · rw [nil,List.append_nil,List.foldl_append,q1.fold,q2.fold]
      rw [none] at updated
      exact updated
    · rw [one,List.append_assoc,List.singleton_append,List.foldl_append,q1.fold,List.foldl_cons,q2.fold]
      rw [← rows] at updated
      exact updated

end Joint.ModuleSupport.Markers
