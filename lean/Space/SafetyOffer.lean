import Space.SafetyVerify

namespace Rule.Space.Safety
open Machine Cost

theorem checked_eval {p n types layout s env path x t}
    (check : Checked p n layout) (full : Complete p.schema s)
    (fit : Fits env types) (code : expect p n types path x t = .ok ()) :
    Returns (eval p.library (restrict p.schema n.point s) env x) t :=
  eval_total (complete_reads full _) check.library fit (expect_type code)

theorem list_total {α β : Type} {xs : List α} {f : α → Result β}
    (ok : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,h⟩ := ok x (by simp)
    obtain ⟨ys,more⟩ := ih (fun a ha => ok a (by simp [ha]))
    exact ⟨y::ys,by rw [List.mapM_cons,h,more]; rfl⟩

theorem decode_keys {v k} (t : Typed v (.many .seq (.key k))) :
    ∃ g, keys k v = .ok g := by
  obtain ⟨xs,rfl,good⟩ := typed_many t
  simp only [Machine.keys,bne_self_eq_false,Bool.false_eq_true,if_false,pure_bind]
  apply list_total
  intro x hx
  obtain ⟨s,rfl⟩ := typed_key (good _ hx)
  exact ⟨s,by simp⟩

theorem decode_messages {v} (t : Typed v outputT) : ∃ ms, messages v = .ok ms := by
  obtain ⟨xs,rfl,good⟩ := typed_many t
  rw [messages]
  apply list_total
  intro x hx
  obtain ⟨who,body,rfl,seatsOk,bodyOk⟩ := typed_pair (good _ hx)
  obtain ⟨tag,args,rfl,textOk,argsOk⟩ := typed_pair bodyOk
  obtain ⟨name,rfl⟩ := typed_key textOk
  obtain ⟨g,group⟩ := decode_keys seatsOk
  obtain ⟨as,arguments⟩ := decode_keys argsOk
  exact ⟨⟨g,name,as⟩,by simp [seats,seatT,textT] at group arguments ⊢; rw [group,arguments]; rfl⟩

theorem eval_seats {z} (total : Returns z groupT) :
    ∃ g, (do seats (← z)) = .ok g := by
  obtain ⟨v,e,t⟩ := total
  obtain ⟨g,h⟩ := decode_keys t
  rw [e]
  exact ⟨g,h⟩

theorem eval_bit {z} (total : Returns z .bit) :
    ∃ g, (do truth (← z)) = .ok g := by
  obtain ⟨v,e,t⟩ := total
  obtain ⟨g,rfl⟩ := typed_bit t
  rw [e]
  exact ⟨g,rfl⟩

theorem values_total {p n layout s e t} (check : Checked p n layout)
    (full : Complete p.schema s) (env) (item : itemTy p n e = .ok t) :
    ∃ xs, eval p.library (restrict p.schema n.point s) env e = .ok (.many .seq t xs) ∧
      Elements xs t := by
  unfold itemTy at item
  obtain ⟨a,ty,h⟩ := ok_bind item
  split at h <;> try contradiction
  cases h
  obtain ⟨v,eq,ok⟩ := eval_total (complete_reads full _) check.library (vacuous env) ty
  obtain ⟨xs,rfl,es⟩ := typed_many ok
  exact ⟨xs,eq,es⟩

def Admitted (dom : Domain V) (binding : Bindings) (types : Layout) :=
  ∀ row ∈ dom.enumerate, ∃ extra, bindValues binding row = .ok extra ∧
    ∀ env, Fits (extra ++ env) types

theorem single_admitted {xs t} (good : Elements xs t) :
    Admitted (.rows (xs.map fun x => [x])) .one [("输入",t)] := by
  intro row mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact ⟨[("输入",x)],rfl,fun env => extend (vacuous env) _ (good x hx)⟩

theorem word_admitted {xs t} (n) (good : Elements xs t) :
    Admitted (.power n xs) (.all t) [("输入",.many .seq t)] := by
  intro row mem
  obtain ⟨_,sub⟩ := (power_iff n xs row).mp mem
  exact ⟨[("输入",.many .seq t row)],rfl,fun env => extend (vacuous env) _
    (valid_seq (fun x hx => good x (sub hx)))⟩

theorem pairs_admitted {xs ys t u} (n) (a : Elements xs t) (b : Elements ys u) :
    Admitted (.cross (.choose n xs) (.inject n ys)) (.separate n t u)
      [("左列",.many .seq t),("右列",.many .seq u)] := by
  intro row mem
  rw [Domain.enumerate] at mem
  obtain ⟨as,chosen,prod⟩ := List.mem_flatMap.mp mem
  obtain ⟨bs,inj,rfl⟩ := List.mem_map.mp prod
  obtain ⟨len,sub⟩ := (mem_selections n (uniq xs) as).mp chosen
  obtain ⟨_,_,sub'⟩ := (mem_injections n (uniq ys) bs (nodup_uniq _)).mp inj
  have goodA : Elements as t := fun x hx => a x ((mem_uniq ..).mp (sub.subset hx))
  have goodB : Elements bs u := fun x hx => b x ((mem_uniq ..).mp (sub' hx))
  subst n
  refine ⟨[("左列",.many .seq t as),("右列",.many .seq u bs)],?_,fun env =>
    extend (extend (vacuous env) _ (valid_seq goodB)) _ (valid_seq goodA)⟩
  simp [bindValues]

end Rule.Space.Safety

namespace Rule.Space.Safety
open Machine Cost

theorem seat_values {p n layout s} (check : Checked p n layout)
    (full : Complete p.schema s) (env) {x label} (good : expect p n [] label x groupT = .ok ()) :
    ∃ v g, eval p.library (restrict p.schema n.point s) env x = .ok v ∧ seats v = .ok g := by
  obtain ⟨v,eq,t⟩ := checked_eval check full (vacuous env) good
  obtain ⟨g,h⟩ := decode_keys t
  exact ⟨v,g,eq,h⟩

theorem offer_total {p n layout s} (check : Checked p n layout)
    (full : Complete p.schema s) (env) :
    ∃ mode dom binding, bindOffer p.library (restrict p.schema n.point s) env n.offer =
      .ok (mode,dom,binding) ∧ Admitted dom binding layout := by
  have h := check.input
  cases e : n.offer <;> simp only [inputEnv,e] at h
  case auto =>
    cases h
    refine ⟨.auto,.rows [[]],.none,rfl,?_⟩
    intro row mem
    simp [Domain.enumerate] at mem
    subst row
    exact ⟨[],rfl,fun _ => vacuous _⟩
  case draw xs =>
    obtain ⟨a,x,k⟩ := ok_bind h
    cases k
    obtain ⟨vs,v,ok⟩ := values_total check full env x
    exact ⟨.draw,_,_,by simp only [bindOffer,v,Bind.bind,Except.bind,Pure.pure,Except.pure],single_admitted ok⟩
  case select who xs =>
    obtain ⟨_,w,k⟩ := ok_bind h
    obtain ⟨a,x,r⟩ := ok_bind k
    cases r
    obtain ⟨v,g,ev,gs⟩ := seat_values check full env w
    obtain ⟨vs,item,ok⟩ := values_total check full env x
    exact ⟨.pick g,_,_,by simp only [bindOffer,ev,gs,item,Bind.bind,Except.bind,Pure.pure,Except.pure],single_admitted ok⟩
  case words who width xs =>
    obtain ⟨_,w,k⟩ := ok_bind h
    obtain ⟨_,size,r⟩ := ok_bind k
    obtain ⟨a,x,y⟩ := ok_bind r
    cases y
    obtain ⟨v,g,ev,gs⟩ := seat_values check full env w
    obtain ⟨v',len,t⟩ := checked_eval check full (vacuous env) size
    obtain ⟨m,rfl⟩ := typed_nat t
    obtain ⟨vs,item,ok⟩ := values_total check full env x
    exact ⟨.pick g,_,_,by simp only [bindOffer,ev,gs,len,item,Bind.bind,Except.bind,Pure.pure,Except.pure],word_admitted m ok⟩
  case matchRows who width xs ys =>
    obtain ⟨_,w,k⟩ := ok_bind h
    obtain ⟨_,size,r⟩ := ok_bind k
    obtain ⟨a,x,hx⟩ := ok_bind r
    obtain ⟨b,y,hy⟩ := ok_bind hx
    cases hy
    obtain ⟨v,g,ev,gs⟩ := seat_values check full env w
    obtain ⟨v',len,t⟩ := checked_eval check full (vacuous env) size
    obtain ⟨m,rfl⟩ := typed_nat t
    obtain ⟨as,ax,u⟩ := values_total check full env x
    obtain ⟨bs,by',z⟩ := values_total check full env y
    exact ⟨.pick g,_,_,by simp only [bindOffer,ev,gs,len,ax,by',Bind.bind,Except.bind,Pure.pure,Except.pure],pairs_admitted m u z⟩

end Rule.Space.Safety
