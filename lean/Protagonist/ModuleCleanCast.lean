import Protagonist.ModuleCleanTyped
import Protagonist.CastPlot
import Rules.EventRoster
import Rules.FriendlyProgressNinja

/-! 初态的八类公开键来自真实制作行。姓名和出生地用 F1 校验，
    复制与十周年的目标取原地址姓名，领地从四版图中取值。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Machine Origin
  CastStage SlotRelation CastWire
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {root : State}

def boardValue (g : Input) (a : String) : V :=
  (((if a == "手下" then none else g.roster.board.lookup a).map
    (V.just ∘ V.key "区域")).getD (.null Casting.areaT))

theorem from_roster (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    {a} (mem : a ∈ d.ns) :
    a ∈ Deal.characterNames ∧ Ledger.startOK (.key "卡" a) (boardValue g a) := by
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨_,parsed,_⟩ := SlotBridge.bindOK.mp begin
  have same := decoded_row dec ((Casting.legal_iff _ _).mp parsed).1
  have hit := Invariant.config_at_start init.1 parsed
    (by decide : "roster" ∈ Casting.layout.map Prod.fst)
  rw [same] at hit
  have roster : Invariant.items root.now "roster" = d.ns.map (card g (d.given g)) := by
    rw [Invariant.items,hit]
    rfl
  have crew := Ledger.reachable_roster init.1 Reach.initial
  have here : card g (d.given g) a ∈ Invariant.items root.now "roster" := by
    rw [roster];exact List.mem_map_of_mem mem
  have name : V.key "卡" a ∈ Invariant.names root.now :=
    List.mem_map.mpr ⟨_,here,rfl⟩
  have all : V.key "卡" a ∈ Invariant.entities root.now := by
    rw [Invariant.entities]
    split
    · exact List.mem_cons_of_mem _ name
    · exact name
  obtain ⟨b,m,eq⟩ := crew.listed _ all
  cases V.key.inj eq |>.2
  exact ⟨m,crew.start _ _ _ _ here⟩

theorem name_ok (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    {a} (m : a ∈ g.names) : a ≠ ";" :=
  fun eq => (by decide : ";" ∉ Deal.characterNames)
    (eq ▸ (from_roster dec init ((reordered dec).symm.subset m)).1)

theorem not_removed (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    {a} (m : a ∈ g.names) : a ≠ "撤下" :=
  fun eq => (by decide : "撤下" ∉ Deal.characterNames)
    (eq ▸ (from_roster dec init ((reordered dec).symm.subset m)).1)

theorem card_ok (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    {a} (m : a ∈ d.ns) : Good (card g (d.given g) a) := by
  have loc := (from_roster dec init m).2
  have area : Good (boardValue g a) := by
    rcases loc with ⟨_,eq⟩|⟨_,k,mem,eq⟩
    · rw [eq];rfl
    · have ne : k ≠ ";" := fun e => (by decide : ";" ∉ "远方" :: Deal.boardNames) (e ▸ mem)
      rw [eq];simp [Good,checks,ne]
  have name : Good (.key "卡" a) := by
    simp [Good,checks,name_ok dec init ((reordered dec).subset m),
      not_removed dec init ((reordered dec).subset m)]
  unfold Good card
  dsimp only
  rw [checks,Bool.and_eq_true]
  refine ⟨name,?_⟩
  rw [checks,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · cases found : (d.given g).lookup a with
    | none => rfl
    | some v => obtain ⟨_,back,_⟩ := v;cases back <;> rfl
  · rw [checks,Bool.and_eq_true]
    refine ⟨area,?_⟩
    rw [checks_many]
    apply List.all_eq_true.mpr
    intro v hit
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hit
    rfl

theorem good_option {flag : Prop} [Decidable flag] {xs : List String} {v : Option String}
    (m : v ∈ (if flag then xs.map some else [none]))
    (clean : ∀ a ∈ xs, a ≠ ";" ∧ a ≠ "撤下") (k : String) : Good (vKey k v) := by
  split at m
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
    simp [vKey,Good,checks,(clean _ mem).1,(clean _ mem).2]
  · cases List.mem_singleton.mp m;rfl

theorem extra_ok (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) :
    Listed (other g d.ex) = true := by
  obtain ⟨copy,target⟩ := decoded_extras dec
  have erase : ∀ x, ∀ a ∈ g.names.erase x, a ≠ ";" ∧ a ≠ "撤下" :=
    fun x _ h => ⟨name_ok dec init (List.mem_of_mem_erase h),not_removed dec init (List.mem_of_mem_erase h)⟩
  have c : Good (keyField d.ex "copy" "卡") := good_option copy (erase _) _
  have t : Good (keyField d.ex "t" "卡") := good_option target (erase _) _
  have territory := (extra_options dec).2
  have z : Good (keyField d.ex "territory" "区域") := by
    by_cases p : "大人物" ∈ g.names
    · have mem : parameter d.ex "territory" ∈ Make.boards.map some := by
        simpa [Plot.alternatives,p] using territory
      obtain ⟨a,m,eq⟩ := List.mem_map.mp mem
      have ne : a ≠ ";" := fun e => (by decide : ";" ∉ Make.boards) (e ▸ m)
      simp [keyField,← eq,Good,checks,vKey,ne]
    · have none : parameter d.ex "territory" = none := by
        simpa [Plot.alternatives,p] using territory
      rw [keyField,none]; rfl
  have n (x) : Good (vNat x) := by cases x <;> rfl
  have field (k) : Good (natField d.ex k) := n _
  have added : Good (vKey "身份" g.p.added) := by cases g.p.added <;> rfl
  have y2 : Good (vKey "规则" g.p.y2) := by cases g.p.y2 <;> rfl
  simp only [Listed,other,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨n _,t,added,c,z,field _,field _,field _,y2,trivial⟩

theorem listed_actual (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) :
    Listed (expected s g d) = true := by
  have moduleOk := Friendly.Evidence.valid_modules (parsed_ok dec init)
    (show (expected s g d).lookup "m" = some (.key "模组" s.m) from rfl)
  have all : Friendly.Evidence.permitted.all (checks publishedSort) = true := by decide +kernel
  have key := List.all_eq_true.mp all _ moduleOk
  rw [Listed,expected,List.all_append]
  refine Bool.and_eq_true_iff.mpr ⟨?_,extra_ok dec init⟩
  have n : Good (vNat s.d) := by cases s.d <;> rfl
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
  refine ⟨key,rfl,rfl,rfl,rfl,rfl,?_,n,rfl,rfl,rfl,?_,?_,trivial⟩
  all_goals
    rw [checks_many]
    apply List.all_eq_true.mpr
    intro v mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  · obtain ⟨_,_,_,_,_⟩ := x;rfl
  · rfl
  · exact card_ok dec init m

end Joint.ModuleSupport.Delta
