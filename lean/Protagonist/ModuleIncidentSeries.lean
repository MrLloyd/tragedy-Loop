import Protagonist.ModuleIncidentSolo

/-! 按实际公开表还原整列相等，排除稀疏计数表被等值重写后次序变化。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

variable {xs ys : Grid} {ks : List Coord} {field : String} {w : Coord}

theorem unchanged_series {len : Nat} (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (before : Plot.headed xs field len) (after : Plot.headed ys field len)
    (eq : ∀ k : Coord, k.head? = some field → k.length = len → value xs k = value ys k)
    (away : field ≠ "=") (changed : w ∈ changedRows xs ys ks) :
    w.head? ≠ some field := by
  obtain ⟨k,hit,ne,rfl⟩ := changed_iff.mp changed
  intro h
  rw [head_canon,report] at h
  have tag : k.head? = some field := by
    cases k with
    | nil => exact False.elim (away (Option.some.inj h).symm)
    | cons => exact h
  refine ne (eq _ tag ?_)
  obtain ⟨⟨_,x⟩,m,rfl⟩ := List.mem_map.mp ((keys _).mp hit)
  rcases List.mem_append.mp m with old|new
  · exact before _ _ old tag
  exact after _ _ new tag

theorem retained {α : Type} {rs : List Coord} {p : Panel} {f : Panel → α}
    (same : ∀ p x, List.head? x ≠ some field → f (p.write x) = f p)
    (away : ∀ x ∈ rs, List.head? x ≠ some field) :
    f (rs.foldl Panel.write p) = f p := by
  induction rs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun _ m => away _ (List.mem_cons_of_mem _ m)),
      same _ _ (away x List.mem_cons_self)]

theorem counters_away (p : Panel) (w : Coord) (other : w.head? ≠ some "实物") :
    (p.write w).counters = p.counters := by
  refine cases_panel p w (fun row t => row.head? ≠ some "实物" → t.counters = p.counters)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · rw [card_effect]; dsimp only; split <;> rfl
  exact False.elim (away rfl)

theorem attached_away (p : Panel) (w : Coord) (other : w.head? ≠ some "附着") :
    (p.write w).attached = p.attached := by
  refine cases_panel p w (fun row t => row.head? ≠ some "附着" → t.attached = p.attached)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · rw [card_effect]; dsimp only; split <;> rfl
  exact False.elim (away rfl)

def EqualStock (s t : State) : Prop :=
  ∃ xs ys, s.now.lookup "tokens" = some (Ledger.cells xs) ∧
    t.now.lookup "tokens" = some (Ledger.cells ys) ∧ ys.Perm xs

theorem same_stock (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root s) (same : t.now.lookup "tokens" = s.now.lookup "tokens") :
    EqualStock s t := by
  obtain ⟨xs,read,_⟩ := Ledger.reachable_stock init pre
  exact ⟨xs,xs,read,same.trans read,.refl _⟩

theorem equal_measure {xs ys : List Ledger.Count} (perm : xs.Perm ys) (key : Ledger.Cell) :
    Ledger.measure key xs = Ledger.measure key ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [Ledger.head_measure,Ledger.head_measure,ih]
  | swap => simp only [Ledger.head_measure];omega
  | trans _ _ left right => exact left.trans right

theorem stock_series (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root s) (act : ActualStep s t n l ms)
    (inside : r ∈ slice s a ms) (kind : r.kind = "盘面") (seen : SeenPanel s t a r) :
    (EqualStock s t → r.post.counters = r.prior.counters) ∧
    ((∀ a, hosts t.now a = hosts s.now a) → r.post.attached = r.prior.attached) := by
  obtain ⟨p,xs,ys,ks,left,right,one,two,keys,_,eq⟩ := seen.grid
  have old := stored_display init pre (by decide) one left
  have now := stored_display init (.extend pre act.edge) (by decide) two right
  have applied : r.post = (changedRows xs ys ks).foldl Panel.write r.prior := by
    rw [← eq]
    obtain ⟨_,_,_,_,rfl⟩ := (records_iff ..).mp inside
    exact if_pos (beq_iff_eq.mpr kind)
  rw [applied]
  constructor
  · intro same
    obtain ⟨vs,ws,read,get,perm⟩ := same
    apply retained (f:=Panel.counters) counters_away
    apply fun w m => unchanged_series keys old.token now.token ?_ (by decide) m
    intro k tag len
    match k with
    | i :: a :: j :: [] =>
      have eq := Option.some.inj tag
      subst i
      rw [old.counter _ _ _ read,now.counter _ _ _ get,equal_measure perm]
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  intro same
  apply retained (f:=Panel.attached) attached_away
  apply fun w m => unchanged_series keys old.item now.item ?_ (by decide) m
  intro k tag len
  match k with
  | i :: a :: [] =>
    have eq := Option.some.inj tag
    subst i
    rw [old.attached,now.attached,same]
  | [] | [_] | _::_::_::_ => simp at len

theorem exact_series (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root s) (act : ActualStep s t n l ms)
    (inside : r ∈ slice s a ms) (kind : r.kind = "盘面") (seen : SeenPanel s t a r) :
    (t.now.lookup "tokens" = s.now.lookup "tokens" → r.post.counters = r.prior.counters) ∧
    ((∀ a, hosts t.now a = hosts s.now a) → r.post.attached = r.prior.attached) := by
  obtain ⟨stock,attached⟩ := stock_series init pre act inside kind seen
  exact ⟨fun same => stock (same_stock init pre same),attached⟩

end Joint.ModuleSupport.Origin.Incident
