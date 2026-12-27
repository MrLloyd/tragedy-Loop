import Rules.EventSources

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Death Invariant
set_option maxRecDepth 8000
set_option maxHeartbeats 700000

theorem before_value {s n env before mid k}
    (w : writesAt Round.program n (snapshot s) env n.effect.pre = .ok before)
    (inst : install Round.program.schema n.point (snapshot s) before = .ok mid)
    (prev : prior n k = true) : mid.now.lookup k = s.now.lookup k := by
  apply (install_frame inst).2.2 k
  left
  rw [writes_names (p := Round.program) (n := n) (s := snapshot s) (env := env) w]
  simpa [prior] using prev

structure Read (s : State) (n : Node) (mid : Snapshot) (ids : List Nat) : Prop where
  frozen : Frozen (view mid) ids s.log.length
  book : items s.now "used" = ids.map V.n
  priorField : ∀ k, prior n k = true → mid.now.lookup k = s.now.lookup k
  empty : n.effect.pre.isEmpty = true → mid = snapshot s

theorem committed {s u n l env k x}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (hw : has n.node k x = true) :
    ∃ mid ids val, Read s n.node mid ids ∧
      eval Round.program.library (view mid) (env ++ n.env) x = .ok val ∧
      u.now.lookup k = some val := by
  obtain ⟨before,mid,v,w,inst,e,read⟩ := commit_lookup run bound (Agree.containsWrite_mem hw)
  rw [actual_view m] at e
  obtain ⟨ids,lookup,frozen⟩ := available (install_complete full inst)
    source_visible.1 source_visible.2.1
  have same (k : String) := before_value (s := s) (n := n.node) (env := env ++ n.env) (k := k) w inst
  have ready : Read s n.node mid ids := by
    constructor
    · rw [(install_frame inst).2.1,snapshot,List.length_map] at frozen
      exact frozen
    · rw [items,← same _ (checked m).2.2.1,lookup]; rfl
    · exact same
    · intro nil
      rw [List.isEmpty_iff.mp nil] at w
      cases w
      cases inst
      rfl
  exact ⟨_,_,_,ready,e,read⟩

theorem fields {s n mid ids k v t}
    (read : Read s n mid ids)
    (grantK : grant Round.program.schema 310 .now k = some t) (pre : prior n k = true)
    (inS : s.now.lookup k = some v) :
    (view mid).now.lookup k = some v := by
  rw [view,restrict,visible_lookup grantK]
  exact (read.priorField _ pre).trans inS

theorem series_value {lib s env ids count name size result}
    (data : Frozen s ids count) (ne : name ≠ "累计." ++ name)
    (success : eval lib s env (series name size) = .ok result) :
    ∃ width, result = numbers (issued ids count width) := by
  obtain ⟨_,_,_,got,_⟩ := Deal.Evidence.flat_trace success
  rw [eval.eq_4] at got
  obtain ⟨v,val,a⟩ := ok_bind got
  cases v <;> try contradiction
  rename_i n
  exact ⟨n,Except.ok.inj (success.symm.trans (issued_exact data name ne val))⟩

def duskEntry := pureDef "G9.强制来源" (seqT .nat)
  (Dusk.sourceIds (Joint.payloads Dusk.amountT Dusk.choice))
def duskRest := suffix Round.program.library duskEntry.key

set_option maxRecDepth 20000 in
theorem dusk_formula : locate duskEntry.key Round.program.library = some (duskEntry,duskRest) := rfl

theorem dusk_value {s env ids count result}
    (data : Frozen s ids count) (success : eval Round.program.library s env dusk = .ok result) :
    ∃ width, result = numbers (issued ids count width) := by
  obtain ⟨a,_,eq⟩ := Event.Bound.call_result dusk_formula success
  exact series_value (lib := duskRest) (env := [(duskEntry.arg,a)])
    (name := "项序") (size := (Joint.payloads Dusk.amountT Dusk.choice).size) data (by decide) eq

def Old (s : State) := (items s.now "used").Nodup
def Sources (s : State) := (items s.now "sources").Nodup
def SingleReady (s : State) :=
  ∃ i, s.now.lookup "serial" = some (.n i) ∧ V.n i ∉ items s.now "used"
def ManyReady (s : State) :=
  ∃ xs, s.now.lookup "sources" = some (.many .seq .nat xs) ∧ (xs ++ items s.now "used").Nodup

theorem old_book {s u n l} (run : execute Round.program s n l = .ok u)
    (fixed : frame n.node "used" = true) : items u.now "used" = items s.now "used" := by
  rw [items,same_field run fixed]; rfl

theorem prepared_many {s u n l}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (many : multiple n.node = true)
    (fixed : frame n.node "used" = true) (old : Old s) : ManyReady u := by
  obtain ⟨env,_,bound,_⟩ := executed_event run
  have build : ∃ x, has n.node "sources" x = true ∧ (x = five ∨ x = event ∨ x = dusk) := by
    simp only [multiple,Bool.or_eq_true] at many
    rcases many with (a|a)|a
    · exact ⟨_,a,.inl rfl⟩
    · exact ⟨_,a,.inr (.inl rfl)⟩
    · exact ⟨_,a,.inr (.inr rfl)⟩
  obtain ⟨x,hx,kind⟩ := build
  obtain ⟨mid,ids,r,read,e,look⟩ := committed full m run bound hx
  have block : ∃ width, r = numbers (issued ids s.log.length width) := by
    rcases kind with rfl | rfl | rfl
    · exact series_value read.frozen (by decide : "五号" ≠ "累计." ++ "五号") e
    · exact series_value read.frozen (by decide : "来源序" ≠ "累计." ++ "来源序") e
    · exact dusk_value read.frozen e
  obtain ⟨width,rfl⟩ := block
  refine ⟨_,look,?_⟩
  rw [old_book run fixed,read.book]
  apply block_nodup
  rw [← read.book]
  exact old

end Rule.Source
