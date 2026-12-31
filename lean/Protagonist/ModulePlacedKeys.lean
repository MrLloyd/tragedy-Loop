import Protagonist.ModuleSupplies
import Protagonist.ModuleIntact

/-! 暗置计数还需要证明键的重数。F4 对旧新并集按完整键去重，增量中每个键最多一行。
    任何收到的盘面消息都只能是本步唯一的一次真实盘差，前后各自取整步的旧新状态。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem keys_distinct {lib snap xs ys ks}
    (read : eval lib snap (bothRows xs ys) rowKeys =
      .ok (.many .seq (seqT Casting.textT) (List.map words ks))) : ks.Nodup := by
  have all : eval lib snap (bothRows xs ys) ((v "旧").cat (v "新")) =
      .ok (table (xs ++ ys)) := by
    simp [v,bothRows,table,E.cat,eval,need,List.lookup_cons,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,V.pack,arrange]
  rw [rowKeys,Casting.unique,eval.eq_4,eval.eq_4,fields_of all] at read
  let names := (xs ++ ys).map Prod.fst
  have eq : V.many .seq (seqT Casting.textT) (arrange .set
      (fun a b : V => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress))
      (names.map words)) = .many .seq (seqT Casting.textT) (ks.map words) := Except.ok.inj read
  suffices (ks.map words).Nodup from (by
    clear read all eq
    induction ks with
    | nil => exact List.nodup_nil
    | cons k ks ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp this
      exact List.nodup_cons.mpr ⟨fun m => fresh (List.mem_map_of_mem m),ih tail⟩)
  rw [← (V.many.inj eq).2.2]
  exact Space.nodup_uniq _

theorem distinct_stream {snap d ms}
    (full : Complete Round.program.schema snap)
    (read : eval deltaLib (Rule.Source.view snap) unitEnv History.delta = .ok d)
    (decoded : messages d = .ok ms) :
    ∃ xs ys ks, Display snap .frozen xs ∧ Display snap .now ys ∧
      (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧ ks.Nodup ∧
      ms = delivered (stream xs ys ks) := by
  rw [History.delta,eval.eq_7] at read
  obtain ⟨_,old,r⟩ := ok_bind read
  obtain ⟨xs,rfl,x⟩ := read_grid full typecheck.1 old_link old
  rw [eval.eq_7] at r
  obtain ⟨_,new,r⟩ := ok_bind r
  obtain ⟨ys,rfl,y⟩ := read_grid full typecheck.2 new_link new
  rw [eval.eq_7] at r
  obtain ⟨_,c,b⟩ := ok_bind r
  obtain ⟨ks,seen,keys⟩ := keys_of deltaLib (Rule.Source.view snap) xs ys
  have made : eval deltaLib (Rule.Source.view snap) (bothRows xs ys) changes =
      .ok (words (stream xs ys ks)) := by
    rw [changes,flat,eval.eq_8,seen,E.empty,eval.eq_1]
    exact fold_rows _ _ _ _ _ []
  cases Except.ok.inj (c.symm.trans made)
  exact ⟨xs,ys,ks,x,y,keys,keys_distinct seen,sent b decoded⟩

theorem no_panel {xs p i r} (silent : QuietMsgs xs) (mem : r ∈ records p i xs) :
    r.kind ≠ "盘面" := by
  obtain ⟨pre,x,tail,e,rfl⟩ := (records_iff _ _ _ _).mp mem
  exact silent x (by simp [e])

theorem only_panel {pre tail : List Msg} {p i r args}
    (front : QuietMsgs pre) (back : QuietMsgs tail)
    (mem : r ∈ records p i (pre ++ ("盘面",args)::tail)) (kind : r.kind = "盘面") :
    r.prior = p ∧ r.msg = ("盘面",args) ∧ r.post = p.step ("盘面",args) := by
  rw [records_append,front.fold] at mem
  have last := (List.mem_append.mp mem).resolve_left (fun h => no_panel front h kind)
  rw [records] at last
  cases (List.mem_cons.mp last).resolve_right (fun h => no_panel back h kind)
  exact ⟨rfl,rfl,rfl⟩

structure SeenPanel (s t : State) (a : String) (r : Read) : Prop where
  before : r.prior = Received s a
  after : r.post = Received t a
  grid : ∃ p xs ys ks, p.frozen = s.now ∧ p.now = t.now ∧
    Display p .frozen xs ∧ Display p .now ys ∧
    (∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst) ∧ ks.Nodup ∧
    panelRows r.msg.2 = changedRows xs ys ks

theorem seen_panel {j first s t n l ms r a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (ran : execute Round.program s n l = .ok t)
    (sent : EffectSupport.published s n l.values = .ok ms)
    (seat : a ∈ who) (safe : Intact first)
    (mem : r ∈ slice s a ms) (kind : r.kind = "盘面") : SeenPanel s t a r := by
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨d,ds,pre,tail,read,dec,q,b,eq⟩ := h.placement init reach a
  rw [Rule.Source.actual_view h.node] at read
  obtain ⟨xs,ys,ks,x,y,keys,nodup,rfl⟩ := distinct_stream (current h init reach) read dec
  have old := safe reach norm lab h _ _ (by decide) x
  have new := safe reach norm lab h _ _ (by decide) y
  have next : post.now = t.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible t a = visible s a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  change r ∈ records (Received s a) _ (col a ms) at mem
  rcases report_shape seat (plain_intact keys old new) with ⟨nil,_⟩|⟨args,one,rows⟩
  · rw [eq,nil,List.append_nil,records_append] at mem
    rcases List.mem_append.mp mem with left|right
    · exact False.elim (no_panel q left kind)
    · exact False.elim (no_panel b right kind)
  · rw [one,List.append_assoc,List.singleton_append] at eq
    rw [eq] at mem
    obtain ⟨before,msg,after⟩ := only_panel q b mem kind
    refine ⟨before,?_,post,xs,ys,ks,h.frozen.2.2.1,next,x,y,keys,nodup,?_⟩
    · rw [after,Received,Received,moved,eq,List.foldl_append,List.foldl_append,q.fold,List.foldl_cons,b.fold]
    · rw [msg]
      exact rows

end Joint.ModuleSupport.Delta
