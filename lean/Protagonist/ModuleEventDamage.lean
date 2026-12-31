import Protagonist.ModuleEventStation

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! G3.死亡联合与替死余量都调用同一个护卫算式。按实际调用栈
    拆回免疫、持护、直接请求重数与转入总量。 -/
open Rule.Death Rule.Friendly.Evidence
variable {batch target extra : E} {v₁ v₂ : V}

def DamageLinks (lib : Library) : Prop :=
  (∃ ds, locate mitigate.key lib = some (mitigate,ds)) ∧
  ∃ ds, locate countByTarget.key lib = some (countByTarget,ds)

theorem has_bit (h : eval lib snap env (target.has extra) = .ok out) : ∃ b, out = .b b := by
  rw [E.has,eval.eq_5] at h
  obtain ⟨x,_,tail⟩ := ok_bind h
  obtain ⟨y,_,e⟩ := ok_bind tail
  cases x <;> try contradiction
  cases e
  exact ⟨_,rfl⟩

theorem count_nat (h : eval lib snap env (.bin .count target extra) = .ok out) :
    ∃ m, out = .n m := by
  rw [eval.eq_5] at h
  obtain ⟨x,_,tail⟩ := ok_bind h
  obtain ⟨y,_,e⟩ := ok_bind tail
  cases x <;> try contradiction
  cases e
  exact ⟨_,rfl⟩

theorem apply_damage (links : DamageLinks lib)
    (run : eval lib snap env (effectOn batch target extra) = .ok out) :
    ∃ b m n t ds arg,
      eval lib snap env (batch.first.second.second.first.has target) = .ok (.b b) ∧
      eval lib snap env (.bin .count batch.first.second.second.second.first target) = .ok (.n m) ∧
      eval lib snap env (.pair batch.second (.un .just target)) = .ok arg ∧
      eval ds snap [(countByTarget.arg,arg)] countByTarget.body = .ok (.n n) ∧
      eval lib snap env extra = .ok (.n t) ∧
      out = .pair (.n (mitigated b m (n+t)).1) (.n (mitigated b m (n+t)).2) := by
  obtain ⟨⟨_,mit⟩,_,cnt⟩ := links
  obtain ⟨_,args,body⟩ := extracted mit run
  obtain ⟨_,_,check,rest,rfl⟩ := Agree.pair_run args
  obtain ⟨_,_,haveG,add,rfl⟩ := Agree.pair_run rest
  obtain ⟨b,rfl⟩ := has_bit check
  obtain ⟨m,rfl⟩ := count_nat haveG
  rw [eval.eq_5] at add
  obtain ⟨x,direct,tail⟩ := ok_bind add
  obtain ⟨y,gain,total⟩ := ok_bind tail
  cases x <;> try contradiction
  cases y <;> try contradiction
  cases total
  obtain ⟨_,arg,compute⟩ := extracted cnt direct
  refine ⟨b,m,_,_,_,_,check,haveG,arg,compute,gain,?_⟩
  exact Except.ok.inj (body.symm.trans (mitigate_eval _ _ _ _ _))

def noRequests := V.many .bag requestTy []

def NoPerson (bag : V) := ∃ xs : List (Nat × V),
  bag = .many .bag requestTy (xs.map rowOf) ∧ ∀ x, hits (.just x) xs = 0

variable {bag : V}

theorem no_damage (outside : NoPerson bag) (links : DamageLinks lib) {input : V}
    (bat : eval lib snap env batch = .ok (.pair input bag))
    (zero : ∀ y, eval lib snap env extra = .ok y → y = .n 0)
    (run : eval lib snap env (effectOn batch target extra) = .ok out) :
    out = .pair (.n 0) (.n 0) := by
  obtain ⟨b,m,n,t,ds,_,_,_,arg,cnt,ext,eq⟩ := apply_damage links run
  cases zero _ ext
  obtain ⟨_,_,read,kind,rfl⟩ := Agree.pair_run arg
  rw [E.second,eval.eq_4,bat] at read;cases read
  rw [eval.eq_4] at kind
  obtain ⟨x,_,someX⟩ := ok_bind kind;cases someX
  obtain ⟨xs,rfl,z⟩ := outside
  have total := tally_exact ds snap (.just x) xs
  rw [z] at total
  cases Except.ok.inj (total.symm.trans cnt)
  simpa [mitigated_eq] using eq

theorem redirect_zero (outside : NoPerson bag) (links : DamageLinks lib) {input protectedSet : V}
    (run : eval lib snap [("重定向",V.pair (.pair input bag) protectedSet)]
      replacementDamage.body = .ok out) : out = .n 0 := by
  rw [replacementDamage,eval.eq_8] at run
  obtain ⟨_,_,tail⟩ := ok_bind run
  split at tail <;> try contradiction
  obtain ⟨_,start,steps⟩ := ok_bind tail
  rw [E.n,eval.eq_1] at start;cases start
  refine Agree.accumulates (· = V.n 0) rfl steps ?_
  rintro _ x y _ rfl step
  rw [eval.eq_5] at step
  obtain ⟨_,acc,rest⟩ := ok_bind step
  rw [eval.eq_2] at acc;cases acc
  obtain ⟨_,extra,total⟩ := ok_bind rest
  rw [E.second,eval.eq_4] at extra
  obtain ⟨_,harm,projection⟩ := ok_bind extra
  rw [no_damage outside links (input:=input) (by rw [E.first,eval.eq_4,eval.eq_2];rfl)
     (by intro y h;rw [E.n,eval.eq_1] at h;exact Except.ok.inj h.symm) harm] at projection
  cases projection
  cases total
  rfl

def untapped := V.pair (.many .set Neighborhood.card []) (.many .bag Neighborhood.card [])

theorem no_injury (outside : NoPerson bag) (links : DamageLinks lib) {input protectedSet : V}
    (row : V) (x : V)
    (step : eval lib snap [("卡位",row),("两项",untapped),("转入总量",.n 0),
      ("替死域",protectedSet),("全批",.pair input bag)]
      (.bind "实际" (effectOn (.var "全批") (E.first (.var "卡位"))
        (.cond (.eq (E.first (.var "卡位")) servant) (.var "转入总量") (.n 0)))
       (.pair (.cond (.bin .and (.un .not (.has (.var "替死域") (E.first (.var "卡位"))))
                (.bin .lt (.n 0) (E.second (.var "实际"))))
            (.cat (E.first (.var "两项")) (.one .set (E.first (.var "卡位"))))
            (E.first (.var "两项")))
         (.cat (E.second (.var "两项")) (.un (.cast .bag)
           (.bin .replicate (E.first (.var "实际")) (E.first (.var "卡位"))))))) = .ok x) :
    x = untapped := by
  rw [eval.eq_7] at step
  obtain ⟨_,effect,body⟩ := ok_bind step
  have effectZero := no_damage outside links (input:=input) (by rw [eval.eq_2];rfl)
    (by
      intro y h
      rcases Rule.Progress.or_cond h with ⟨_,z⟩ | ⟨_,z⟩
      · rw [eval.eq_2] at z; cases z; rfl
      · rw [E.n,eval.eq_1] at z;cases z;rfl) effect
  rw [effectZero] at body
  obtain ⟨_,_,dead,spend,rfl⟩ := Agree.pair_run body
  rcases Rule.Progress.or_cond dead with ⟨bad,_⟩ | ⟨_,ok⟩
  · rw [eval.eq_5] at bad
    obtain ⟨x,_,rest⟩ := ok_bind bad
    rw [eval.eq_5,E.n,eval.eq_1,E.second,eval.eq_4,eval.eq_2] at rest
    obtain ⟨_,test,ok⟩ := ok_bind rest
    cases test
    cases x with
    | b bit => cases bit <;> simp [Binary.apply] at ok
    | _ => contradiction
  rw [E.first,eval.eq_4,eval.eq_2] at ok;cases ok
  rw [E.cat,eval.eq_5,E.second,eval.eq_4,eval.eq_2] at spend
  obtain ⟨_,acc,tail⟩ := ok_bind spend
  cases acc
  rw [eval.eq_4,eval.eq_5,E.first,eval.eq_4,eval.eq_2] at tail
  obtain ⟨_,cast,done⟩ := ok_bind tail
  obtain ⟨_,rep,cast⟩ := ok_bind cast
  obtain ⟨_,qty,next⟩ := ok_bind rep
  cases qty
  obtain ⟨_,_,repeated⟩ := ok_bind next
  cases repeated;cases cast;cases done
  simp [untapped,V.pack,arrange]

end Joint.ModuleSupport.Origin.Track
