import Rules.EventRoster
import Rules.ProgressSplit
import Rules.FriendlyProgressRoute
import Rules.DealSafetyCollect
import Rules.ProgressNewAct

/-! G2 直接移动、从者跟随、幻想移除均逐项保留位置表的卡键。 -/
namespace Rule.Position
open Casting Deal Deal.Evidence Progress Machine Space.Cost Space.Safety
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem first_key {lib snap env name x y}
    (e : eval lib snap ((name,x)::env) (v name).first = .ok y) : y = Invariant.key x := by
  simp only [E.first,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Bind.bind,
    Except.bind] at e
  cases x <;> cases e
  rfl

theorem map_keys {lib s env name body src t xs out}
    (input : eval lib s env src = .ok (.many .seq t xs))
    (run : eval lib s env (collect name src locT body) = .ok out)
    (one : ∀ x ∈ xs, ∀ tail y, eval lib s ((name,x)::tail) body = .ok y →
      Invariant.key y = Invariant.key x) :
    ∃ ys, out = .many .seq locT ys ∧ ys.map Invariant.key = xs.map Invariant.key := by
  obtain ⟨_,_,ys,_,rfl,extra⟩ := flat_trace run
  have along := collected (R := fun x y => Invariant.key y = Invariant.key x)
    run input (fun x h _ y row => one x h _ y row)
  refine ⟨_,rfl,?_⟩
  clear input one run extra
  induction along with
  | nil => rfl
  | cons e _ ih => simp only [List.map_cons,e,ih]

theorem replace_key {lib s env name x y test who z}
    (implies : eval lib s ((name,x)::env) test = .ok (.b true) →
      eval lib s ((name,x)::env) ((v name).first.eq who) = .ok (.b true))
    (run : eval lib s ((name,x)::env) (.cond test (who.pair z) (v name)) = .ok y) :
    Invariant.key y = Invariant.key x := by
  rcases or_cond run with ⟨g,left⟩|⟨_,right⟩
  · obtain ⟨a,head,hit⟩ := equal_values (implies g)
    obtain ⟨_,_,read,_,rfl⟩ := Agree.pair_run left
    rw [hit] at read
    cases read
    exact first_key head
  · simp [v,eval.eq_2,List.lookup_cons,need] at right
    rw [right]

def movement := Formula.mk "G2.移位" "本批" (.pair (seqT locT) (.opt cardT)) (seqT locT)
  (relocate (v "本批").first (v "本批").second)
def direct := Formula.mk "G2.直接" "直接" (seqT locT) (seqT locT) (directMove (v "直接"))
def movesLib := Progress.after Round.program.library "G2.移位"
def directLib := Progress.after movesLib "G2.直接"

theorem move_site : locate "G2.移位" Round.program.library = some (movement,movesLib) := rfl
theorem direct_site : locate "G2.直接" movesLib = some (direct,directLib) := rfl

theorem moved {s : Snapshot} {env input out xs}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (run : eval Round.program.library s env (.call "G2.移位" input) = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ ys.map Invariant.key = xs.map Invariant.key := by
  obtain ⟨_,_,body⟩ := Friendly.Evidence.extracted move_site run
  change eval movesLib _ _ (relocate _ _) = _ at body
  rw [relocate,eval.eq_7] at body
  obtain ⟨_,first,next⟩ := ok_bind body
  obtain ⟨_,_,dir⟩ := Friendly.Evidence.extracted direct_site first
  change eval directLib _ _ (directMove _) = _ at dir
  unfold directMove at dir
  obtain ⟨mid,rfl,same⟩ := map_keys (field_now old) dir (by
    intro x _ tail y row
    obtain ⟨_,_,key,_,rfl⟩ := Agree.pair_run row
    exact first_key key)
  have read : ∀ env, eval movesLib s (("直接移位",.many .seq locT mid)::env)
      (v "直接移位") = .ok (.many .seq locT mid) := by
    intro env; rw [v,eval.eq_2]; rfl
  obtain ⟨ys,eq,h⟩ := map_keys (read _) next (by
    intro x _ tail y row
    exact replace_key (fun test => (checked_both test).1) row)
  exact ⟨ys,eq,h.trans same⟩

theorem removed {s : Snapshot} {env input out xs}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (run : eval Round.program.library s env (Friendly.withoutFantasy (.call "G2.移位" input)) = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ ys.map Invariant.key = xs.map Invariant.key := by
  rcases or_cond run with ⟨_,effect⟩|⟨_,effect⟩
  · obtain ⟨_,_,_,read,_,_⟩ := flat_trace effect
    obtain ⟨mid,eq,same⟩ := moved old read
    cases eq
    obtain ⟨ys,e,h⟩ := map_keys read effect (by
      intro x _ tail y row
      exact replace_key id row)
    exact ⟨ys,e,h.trans same⟩
  · exact moved old effect


def preserved : E → Bool
  | .call k _ => k == "G2.移位"
  | .cond g x (.call k a) =>
    sameE (.cond g x (.call k a)) (Friendly.withoutFantasy (.call "G2.移位" a))
  | _ => false

def changeOK (n : Node) :=
  stableField n "loc" ||
    (n.key == "复原" && Agree.containsWrite n.effect.pre "loc" (expr "G5.复原") &&
      !(n.effect.patch.map Prod.fst).contains "loc") ||
    (n.key == "决战准备" && singleWrite n "loc" Flow.resetLoc) ||
    singleWrite n "loc" (expr "G5.登场") ||
    (!(n.effect.pre.map Prod.fst).contains "loc" &&
      (grant Round.program.schema n.point .now "loc").isSome &&
      n.effect.patch.any (fun w => w.1 == "loc" && preserved w.2))

theorem check_nodes : Round.program.nodes.all changeOK = true := by decide +kernel

theorem same_keys {s : Snapshot} {env e out xs}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (tag : preserved e = true)
    (run : eval Round.program.library s env e = .ok out) :
    ∃ ys, out = .many .seq locT ys ∧ ys.map Invariant.key = xs.map Invariant.key := by
  unfold preserved at tag
  split at tag <;> try contradiction
  · rw [beq_iff_eq.mp tag] at run
    exact moved old run
  · rw [sameE_eq tag] at run
    exact removed old run

inductive Change (s t : State) : Prop where
  | reset (src : s.pc = pcAt "复原")
      (result : ∃ env v, eval Round.program.library (view 0 s) env (expr "G5.复原") = .ok v ∧
         t.now.lookup "loc" = some v) : Change s t
  | duel (src : s.pc = pcAt "决战准备")
      (result : ∃ env v, eval Round.program.library (view 0 s) env Flow.resetLoc = .ok v ∧
         t.now.lookup "loc" = some v) : Change s t
  | arrival (result : ∃ env v, eval Round.program.library (view 0 s) env (expr "G5.登场") = .ok v ∧
         t.now.lookup "loc" = some v) : Change s t
  | same (eq : Invariant.located t.now = Invariant.located s.now)
      (cause : t.now.lookup "loc" = s.now.lookup "loc" ∨
        ∃ (snap : Snapshot), ∃ env e out, snap.now.lookup "loc" = s.now.lookup "loc" ∧ preserved e = true ∧
          eval Round.program.library snap env e = .ok out ∧ t.now.lookup "loc" = some out) : Change s t

theorem loc_read {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) :
    ∃ xs, s.now.lookup "loc" = some (.many .seq locT xs) ∧ Elements xs locT := by
  obtain ⟨_,e,well⟩ := state_read (Invariant.reachable_layout init reach).1
    (by decide +kernel : grant Round.program.schema 0 .now "loc" = some (.many .seq locT))
  obtain ⟨xs,rfl,h⟩ := typed_many well
  exact ⟨xs,e,h⟩

theorem changes {c first s t l} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t) : Change s t := by
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨_,here,mem,key,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event exec
  have pc : s.pc = pcAt n.node.key := by
    rcases (Finale.round_prefix init reach).2 with ⟨k,pc⟩|⟨_,_,done⟩
    · rw [pc] at here
      rw [pc,key,← Control.Work.run.inj (Control.Cursor.live.inj here).1]

    · rw [done] at here; contradiction
  have entry {x} (check : singleWrite n.node "loc" x = true) :
      ∃ args v, eval Round.program.library (view 0 s) args x = .ok v ∧ t.now.lookup "loc" = some v := by
    obtain ⟨none,hit⟩ := Bool.and_eq_true_iff.mp check
    rw [← any_view mem]
    exact ⟨_,simple_lookup exec bound (List.isEmpty_iff.mp none) (Agree.containsWrite_mem hit)⟩
  have cert := List.all_eq_true.mp check_nodes _ mem
  simp only [changeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at cert
  rcases cert with (((keep|⟨⟨name,pre⟩,post⟩)|⟨name,hit⟩)|add)|⟨⟨fixed,access⟩,m⟩
  · exact .same (by simp only [Invariant.located,Invariant.items,kept_field exec keep]) (.inl (kept_field exec keep))
  · rw [name] at pc
    refine .reset pc ?_
    rw [← any_view mem]
    exact Event.Evidence.pre_lookup exec (Agree.containsWrite_mem pre) (by simpa using post)
  · rw [name] at pc
    exact .duel pc (entry hit)
  · exact .arrival (entry add)
  · obtain ⟨⟨a,e⟩,has,shape⟩ := List.any_eq_true.mp m
    obtain ⟨name,tag⟩ := Bool.and_eq_true_iff.mp shape
    have eq : a = "loc" := beq_iff_eq.mp name
    subst a
    obtain ⟨_,mid,v,w,put,evaled,look⟩ := commit_lookup exec bound has
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp access
    have keep : mid.now.lookup "loc" = s.now.lookup "loc" := by
      apply (install_frame put).2.2 _ (.inl ?_)
      rw [writes_names (p:=Round.program) (n:=n.node) (s:=snapshot s) (env:=env ++ n.env) w]
      simpa using fixed
    obtain ⟨xs,old,_⟩ := loc_read init reach
    obtain ⟨ys,rfl,eq⟩ := same_keys (s:=restrict Round.program.schema n.node.point mid)
      ((visible_lookup ok _).trans (keep.trans old)) tag evaled
    exact .same (by simp only [Invariant.located,Invariant.items,look,old,eq])
      (.inr ⟨restrict Round.program.schema n.node.point mid,_,_,_,(visible_lookup ok _).trans keep,tag,evaled,look⟩)

def arrived := (expr "G5.新登场").cat (f "loc")
theorem enter_link : Linked Round.program.library "G5.登场" "_单位" arrived := ⟨_,_,rfl,rfl,rfl⟩
theorem enter_view {s : State} : (view 0 s).now.lookup "loc" = s.now.lookup "loc" :=
  window (t:=seqT locT) (by decide +kernel)

def enterLib := Progress.after Round.program.library "G5.登场"
theorem arrive_link : Linked enterLib "G5.新登场" "_单位" appear := ⟨_,_,rfl,rfl,rfl⟩

theorem pair_or_empty {lib snap env g a b u}
    (run : eval lib snap env (.cond g (.one .seq (E.pair a b)) (.empty .seq locT)) = .ok u) :
    ∃ ty xs, u = .many .seq ty xs := by
  rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
  · rw [E.one,eval.eq_4] at yes
    obtain ⟨_,_,h⟩ := ok_bind yes
    cases h
    exact ⟨_,_,rfl⟩
  · rw [E.empty,eval.eq_1] at no
    cases no
    exact ⟨_,_,rfl⟩

theorem enter_seq {snap env out}
    (run : eval enterLib snap env (expr "G5.新登场") = .ok out) :
    ∃ ty xs, out = .many .seq ty xs := by
  rw [unit_call arrive_link,appear,eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [E.cat,eval.eq_5] at run
  obtain ⟨_,one,run⟩ := ok_bind run
  obtain ⟨_,two,run⟩ := ok_bind run
  obtain ⟨_,_,rfl⟩ := pair_or_empty one
  obtain ⟨_,_,rfl⟩ := pair_or_empty two
  cases run
  exact ⟨_,_,rfl⟩

theorem arrival_rows {s t : State} {xs env out}
    (old : s.now.lookup "loc" = some (.many .seq locT xs))
    (run : eval Round.program.library (view 0 s) env (expr "G5.登场") = .ok out)
    (look : t.now.lookup "loc" = some out) :
    ∃ ty headRows, eval (Progress.after Round.program.library "G5.登场") (view 0 s)
      [("_单位",.b true)] (expr "G5.新登场") = .ok (.many .seq ty headRows) ∧
      Invariant.items t.now "loc" = headRows ++ Invariant.items s.now "loc" := by
  rw [unit_call enter_link,arrived,E.cat,eval.eq_5] at run
  obtain ⟨val,e,run⟩ := ok_bind run
  rw [field_now (enter_view.trans old)] at run
  obtain ⟨ty,ys,rfl⟩ := enter_seq e
  cases run
  exact ⟨ty,ys,e,by simp only [Invariant.located,Invariant.items,look,old,V.pack,arrange,List.map_append]⟩
theorem monotone {c first s t l} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t)
    (notRestore : s.pc ≠ pcAt "复原") (notDuel : s.pc ≠ pcAt "决战准备") :
    Invariant.located s.now ⊆ Invariant.located t.now := by
  cases changes init reach edge with
  | reset h => exact False.elim (notRestore h)
  | duel h => exact False.elim (notDuel h)
  | same eq _ => rw [eq]; exact List.Subset.refl _
  | arrival proof =>
    obtain ⟨_,old,_⟩ := loc_read init reach
    obtain ⟨_,_,run,look⟩ := proof
    obtain ⟨_,_,_,eq⟩ := arrival_rows (t:=t) old run look
    simp only [Invariant.located,eq,List.map_append]
    exact List.subset_append_right _ _

end Rule.Position
