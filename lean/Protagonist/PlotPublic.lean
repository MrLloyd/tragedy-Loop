import Protagonist.PlotProjection

/-! 公开盘迹。按 F4 的整行变动作归纳，比较在同批逐行写回之前冻结。
    隐含的第一份领地由同一制作授予。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Space.Safety Rule.Deal Rule.Ledger
open Joint.ModuleSupport.Delta
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

structure Aligned (p : Choice) (r : Row) (s : Public) : Prop where
  clock : Time r s.cycle s.day s.phase
  amount : ∀ z ∈ boardNames, ∀ vals, r.lookup "tokens" = some (cells vals) →
    s.amount z = Ledger.measure (z,"密") vals
  person : ∀ a z, ShownAt r a z → V.key "卡" a ∉ Invariant.items r "dead" →
    z ∈ "远方" :: boardNames → s.live.lookup a = some z
  extra : ∀ a ∈ characterNames, V.key "位置" a ∈ Invariant.items r "attached" →
    a ∈ s.attached
  land : ∀ z ∈ boardNames, r.lookup "territory" = some (.just (.key "区域" z)) →
    s.territory.or p.territory = some z

theorem counter_read (n : Nat) : ((quoted n).headD "撤下").toNat?.getD 0 = n := by
  unfold quoted
  split
  · subst n
    rw [List.headD_cons,absent_nat];rfl
  · rw [List.headD_cons,ModuleSupport.decimal_index];rfl

theorem board_ok {z} (listed : z ∈ boardNames) : Make.boards.contains z = true := by
  rw [show Make.boards = boardNames by decide,List.contains_iff_mem]
  exact listed

theorem amount_post (s : Public) {z} (listed : z ∈ boardNames) (n : Nat) :
    (s.write (["实物",z,"密","="] ++ quoted n)).amount z = n := by
  have one : quoted n = [(quoted n).headD "撤下"] := by unfold quoted;split <;> rfl
  rw [one,List.cons_append,List.cons_append,List.cons_append,List.cons_append,List.nil_append,
    amount_write,board_ok listed,if_pos rfl]
  simp only [Public.amount,List.lookup_cons,beq_self_eq_true,Option.getD_some]
  exact counter_read n

variable {p : Choice} {r t : Row} {xs ys : Grid} {ks : List Coord}
  {s : Public}

theorem Aligned.step (prior : Aligned p r s)
    (left : GridAt r xs) (right : GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (old : Ready r) (full : Covers Round.program.schema t) :
    Aligned p t ((changedRows xs ys ks).foldl Public.write s) := by
  constructor
  · obtain ⟨b,e,q,time⟩ := covers_time full
    have shown := plot_clock keys (left.time prior.clock) (right.time time) s ⟨rfl,rfl,rfl⟩
    rw [shown.1,shown.2.1,shown.2.2]
    exact time
  · intro z listed vals actual
    refine write_slot keys (key:=["实物",z,"密"]) (tag:="实物") rfl (by decide) (by decide)
      left.token right.token (fun p => p.amount z = Ledger.measure (z,"密") vals) ?_ ?_ s ?_
    · intro a row other keep
      exact (omitted_amount z a row other).trans keep
    · intro a
      rw [report,right.amount z _ actual]
      exact amount_post a listed _
    · intro equal
      obtain ⟨v,look,_⟩ := old
      rw [left.amount z _ look,right.amount z _ actual] at equal
      rw [prior.amount z listed v look,← counter_read (Ledger.measure (z,"密") v),equal,counter_read]
  · intro a z atZ alive nearby
    have placed := (right.live a z).mpr ⟨atZ,alive⟩
    refine write_slot keys (key:=["角色",a]) (tag:="角色") rfl (by decide) (by decide)
      left.person right.person (fun p => p.live.lookup a = some z) ?_ ?_ s ?_
    · intro b row other keep
      exact (omitted_live a b row other).trans keep
    · intro b
      rw [report,placed]
      change (b.write ("角色"::a::"="::[z,"活"])).live.lookup a = _
      rw [live_write]
      have ok : (z == "远方" || Make.boards.contains z) = true := by
        rcases List.mem_cons.mp nearby with rfl|valid
        · simp
        · rw [board_ok valid,Bool.or_true]
      simp only [ok,if_true,List.lookup_cons,beq_self_eq_true]
    · intro equal
      obtain ⟨earlier,living⟩ := (left.live a z).mp (equal.trans placed)
      exact prior.person a z earlier living nearby
  · intro a listed attached
    have outside : a ≠ "库存" := fun eq => (by decide : "库存" ∉ characterNames) (eq ▸ listed)
    obtain ⟨n,pos,v⟩ := (right.extra _ outside).mp attached
    refine write_slot keys (key:=["附着",a]) (tag:="附着") rfl (by decide) (by decide)
      left.item right.item (fun p => a ∈ p.attached) (omitted_attached a) ?_ s ?_
    · intro b
      rw [report,v]
      change a ∈ (if (toString n).toNat?.getD 0 > 0 then a::b.attached.erase a else b.attached.erase a)
      rw [ModuleSupport.decimal_index,Option.getD_some,if_pos pos]
      exact List.mem_cons_self ..
    · intro equal
      exact prior.extra _ listed ((left.extra _ outside).mpr ⟨n,pos,equal.trans v⟩)
  · intro z listed zone
    have actual := (right.land z listed).mpr zone
    refine write_slot keys (key:=["领地"]) (tag:="领地") rfl (by decide) (by decide)
      left.area right.area (fun s => s.territory.or p.territory = some z) ?_ ?_ s ?_
    · intro b row other keep
      rw [omitted_land b row other];exact keep
    · intro b
      rw [report,actual]
      change (if Make.boards.contains z then some z else none).or p.territory = some z
      rw [board_ok listed,if_pos rfl];rfl
    · intro equal
      exact prior.land z listed ((left.land z listed).mp (equal.trans actual))

end Joint.Plot
