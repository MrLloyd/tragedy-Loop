import Rules.FriendlyGiftDelegate
namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def activeRegion := ["拒绝判定","友好发动","友好提交","友好后段","异界复活","异界提交","异界死时",
   "异界死时提交","异界死时尾","异界死时再","友好续行","妹妹内调"]

def changes (n : Node) := (n.effect.pre ++ n.effect.patch).map Prod.fst
def checkGate (n : Node) (g : E) : Target → Bool
  | .nested => false
  | .done => true
  | .jump k =>
    if !(activeRegion.contains k) then true
    else if n.key == "五任意" then sameE g Round.isFriend
    else if n.key == "六友好" || n.key == "妹妹内调" then true
    else activeRegion.contains n.key &&
      (!(changes n).contains "activeUse" || n.key == "拒绝判定")

theorem gate_graph : program.nodes.all (fun n => n.effect.exits.all
    (fun r => checkGate n r.1 (target r.2))) := by decide +kernel

theorem active_written {s n l u env}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    {q label} {cond : E} {other} (pre : n.node.effect.pre = [])
    (patch : ("activeUse",E.cond cond (.un .just (declaredUse q label)) other) ∈ n.node.effect.patch)
    (absent : other = absentUse ∨ eval program.library (atPoint s n.node.point) (env ++ n.env) cond =
      .ok (.b true)) :
    Valid u Safe := by
  obtain ⟨v,e,now⟩ := simple_lookup run bound pre patch
  intro a hit
  rw [now] at hit
  rw [Option.some.inj hit,eval.eq_6] at e
  obtain ⟨_,test,e⟩ := ok_bind e
  split at e <;> try contradiction
  split at e
  · rw [eval.eq_4] at e
    obtain ⟨_,choice,ok⟩ := ok_bind e
    cases ok
    exact safe_declaration choice
  · rename_i no
    rcases absent with rfl|yes
    · rw [absentUse,eval.eq_1] at e
      cases e
    · unfold atPoint at yes
      rw [yes] at test
      cases test
      contradiction

theorem five_entry {s n l u env}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (node : n.node = optional.head (by decide))
    (taken : eval program.library (atPoint s n.node.point) (env ++ n.env) Round.isFriend = .ok (.b true)) :
    Valid u Safe := by
  have pos : ("activeUse",E.cond Round.isFriend (.un .just fiveUse) (f "activeUse")) ∈ n.node.effect.patch :=
    by rw [node]; exact List.mem_iff_getElem?.mpr ⟨actPrep.length,rfl⟩
  obtain ⟨_,_,v,_,_,e,lookup⟩ := commit_lookup run bound pos
  intro a hit
  rewrite [lookup] at hit
  rw [Option.some.inj hit] at e
  have yes : ∀ mid, eval program.library mid (env ++ n.env) Round.isFriend = .ok (.b true) := by
    intro mid
    simpa only [Round.isFriend,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using taken
  rw [Death.eval_cond (yes _),if_pos rfl,eval.eq_4] at e
  obtain ⟨_,choice,ok⟩ := ok_bind e
  cases ok
  exact safe_declaration choice

theorem pass_response {s n l u env P r}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (pre : n.node.effect.pre = []) (patch : n.node.effect.patch = acceptPatch r)
    (point : n.node.point = 201) (ok : Valid s P) : Valid u P := by
  have pos : ("activeUse",E.cond r absentUse (f "activeUse")) ∈ n.node.effect.patch :=
    by rw [patch]; exact List.mem_iff_getElem?.mpr ⟨5,rfl⟩
  obtain ⟨_,e,lookup⟩ := simple_lookup run bound pre pos
  intro a hit
  rw [lookup] at hit
  rw [Option.some.inj hit,eval.eq_6] at e
  obtain ⟨_,_,e⟩ := ok_bind e
  split at e <;> try contradiction
  split at e
  · rw [absentUse,eval.eq_1] at e
    cases e
  · have permit : grant program.schema n.node.point .now "activeUse" = some (.opt useT) := by
      rw [point]; decide +kernel
    apply ok
    rw [f,eval.eq_3,readAt] at e
    exact (visible_lookup permit s.now).symm.trans (need_hit e)

theorem inner_entry {s n l u env}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (node : n.node = slot 10) :
    ∀ a, u.now.lookup "activeUse" = some (.just a) →
      eval program.library (atPoint s 205) (env ++ n.env) relay = .ok a := by
  have pos : ("activeUse",E.un .just relay) ∈ n.node.effect.patch :=
    by rw [node]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨_,e,lookup⟩ := simple_lookup run bound (by rw [node]; rfl) pos
  intro a hit
  rw [lookup] at hit
  rw [Option.some.inj hit,eval.eq_4] at e
  obtain ⟨_,choice,ok⟩ := ok_bind e
  cases ok
  rw [node] at choice
  exact choice

theorem response_or_keep {s n l u env P}
    (run : execute program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (mem : n.node ∈ program.nodes)
    (fixed : "activeUse" ∉ changes n.node ∨ n.node.key = "拒绝判定")
    (prior : Valid s P) : Valid u P := by
  rcases fixed with f|e
  · exact fun a h => prior a ((untouched run f).symm.trans h)
  · have m : n.node ∈ named "拒绝判定" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr e⟩
    rw [show named "拒绝判定" = [slot 3,slot 4] by rfl] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with eq|eq
    · let opts := expr "G7.回应"
      exact pass_response (r := (Casting.get (nth opts) (act "")).first.eq (txt "拒绝"))
        run bound (by rw [eq];rfl) (by rw [eq];rfl) (by rw [eq];rfl) prior
    · exact pass_response (r := declined)
        run bound (by rw [eq];rfl) (by rw [eq];rfl) (by rw [eq];rfl) prior

def Route (n : Node) (g : E) :=
  (n.key = "五任意" ∧ g = Round.isFriend) ∨ n.key = "六友好" ∨ n.key = "妹妹内调" ∨
   (n.key ∈ activeRegion ∧ ("activeUse" ∉ changes n ∨ n.key = "拒绝判定"))

theorem into_region {c first s u l k}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s)
    (edge : step program s l = .ok u) (pc : u.pc = pcAt k) (dest : k ∈ activeRegion) :
    ∃ n : Normal, ∃ env g, s.pc = pcAt n.node.key ∧ n.node ∈ program.nodes ∧
      execute program s n l = .ok u ∧ bindValues n.binding l.values = .ok env ∧
      eval program.library (atPoint s n.node.point) (env ++ n.env) g = .ok (.b true) ∧
      Route n.node g := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨f,active,mem,key,_⟩ := normalized_offer norm
  obtain ⟨j,jump⟩ := (Finale.round_prefix init reachable).2.resolve_right
    (by rintro ⟨a,b,h⟩; rw [active] at h; cases h)
  rw [active] at jump
  simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at jump
  obtain ⟨g,out,env,used,step,bound,taken⟩ := crossed run pc
  refine ⟨n,env,g,?_,mem,run,bound,taken,?_⟩
  · rw [key,active,jump.1,jump.2]; rfl
  · have check : checkGate n.node g (target out) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp gate_graph n.node mem) (g,out) used
    simp only [reaches,Bool.or_eq_true,beq_iff_eq] at step
    rcases step with live|nested
    · rw [live,checkGate,List.contains_iff_mem.mpr dest] at check
      simp only [Bool.not_true,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq,List.contains_iff_mem,Bool.not_eq_true'] at check
      split at check
      · rename_i five
        exact .inl ⟨five,sameE_eq check⟩
      · split at check
        · rename_i first
          exact .inr (first.imp_right Or.inl)
        · exact .inr (.inr (.inr (by simpa using check)))
    · rw [nested] at check
      cases check

end Rule.Friendly.Evidence.Gift
