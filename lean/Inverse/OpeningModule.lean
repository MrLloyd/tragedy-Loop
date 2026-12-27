import Inverse.FirstWitness
import Inverse.RecoverDay

/-! 正式初见的模组字段从原制作到首盘读取。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem init_module {r s m} (init : SharedChecks.initRow r = .ok s)
    (hm : r.lookup "m" = some (.key "模组" m)) :
    s.now.lookup "m" = some (.key "模组" m) := by
  unfold SharedChecks.initRow at init
  obtain ⟨_,_,init⟩ := ok_bind init
  obtain ⟨_,put,init⟩ := ok_bind init
  cases init
  have same := (install_frame put).2.2 "m" (.inr rfl)
  rw [same]
  simp only [List.lookup_append,hm]; rfl

private theorem columns_ok {α : Type} {f : α → Result V} {xs : List (String × α)}
    {ys : List (String × Json)} (ok : xs.mapM (fun (k,x) => do pure (k,Protocol.render (← f x))) = .ok ys) :
    ys.map Prod.fst = xs.map Prod.fst ∧ ∀ k x, (k,x) ∈ xs → ∃ y, f x = .ok y ∧ (k,Protocol.render y) ∈ ys := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons hd tail ih =>
    rcases hd with ⟨key,z⟩
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,ok⟩ := ok_bind ok
    obtain ⟨_,rest,ok⟩ := ok_bind ok
    cases ok
    obtain ⟨v,hv,one⟩ := ok_bind one
    cases one
    obtain ⟨keys,each⟩ := ih rest
    refine ⟨by simp [keys],?_⟩
    intro k x hm
    rcases List.mem_cons.mp hm with eq|mem
    · cases eq; exact ⟨v,hv,List.mem_cons_self⟩
    · obtain ⟨y,hy,hm⟩ := each k x mem
      exact ⟨y,hy,List.mem_cons_of_mem _ hm⟩

private theorem cons_fields {xs : Fields} {k : String} {ks}
    (h : xs.map Prod.fst = k :: ks) : ∃ v ys, xs = (k,v) :: ys ∧ ys.map Prod.fst = ks := by
  match xs with
  | [] => contradiction
  | (s,v)::ys =>
    simp at h
    exact ⟨v,ys,by rw [h.1],h.2⟩

/-- 初见中其余八个值保持不变。 -/
structure Header where
  secret : Json
  talk : Json
  loops : Json
  days : Json
  duel : Json
  rules : Json
  roles : Json
  incidents : Json

def Header.raw (v : Header) (m : String) (ds : List Day) : Json :=
  Json.mkObj [("secret",v.secret),("m",.str m),("talk",v.talk),("loops",v.loops),
    ("days",v.days),("d",v.duel),("calendar",toJson ds),("rules",v.rules),
    ("roles",v.roles),("incidents",v.incidents)]

def Header.sorted (v : Header) (m : String) (ds : List Day) : Json :=
  (v.raw m ds).setObjVal! "calendar" (toJson (ds.mergeSort (fun x y => x.1 ≤ y.1)))

private theorem first_header {s c i j m ds} (hm : s.now.lookup "m" = some (.key "模组" m))
    (cal : (eval Round.program.library (restrict Round.program.schema 0 (snapshot s)) []
      (Casting.expr "F4.公开日历")).map Protocol.render = .ok (toJson (ds : List Day)))
    (ok : Protocol.first Round.program s c i = .ok j) :
    ∃ v : Header, j = v.raw m ds := by
  have field : eval Round.program.library (restrict Round.program.schema 0 (snapshot s)) []
      (.field .now "m") = .ok (.key "模组" m) := by
    have grantM : grant Round.program.schema 0 .now "m" = some Casting.scopeT := rfl
    rw [eval.eq_3]
    simp only [readAt,restrict,visible_lookup grantM,snapshot,hm,need]
  unfold Protocol.first at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨vals,hvals,ok⟩ := ok_bind ok
  obtain ⟨data,hdata,ok⟩ := ok_bind ok
  let run := eval Round.program.library (restrict Round.program.schema 0 (snapshot s)) []
  obtain ⟨kv,each⟩ := columns_ok (f := fun k => run (.field .now k)) hvals
  obtain ⟨kd,eachD⟩ := columns_ok (f := fun k => run (Casting.expr k)) hdata
  obtain ⟨day,hd,memD⟩ := eachD "calendar" "F4.公开日历" List.mem_cons_self
  change eval _ _ _ _ = _ at hd
  rw [hd] at cal
  have eqD : Protocol.render day = toJson ds := Except.ok.inj cal
  obtain ⟨v,hv,mem⟩ := each "m" "m" List.mem_cons_self
  change eval _ _ _ _ = _ at hv
  rw [field] at hv
  cases hv
  simp only [List.map_cons,List.map_nil] at kv kd
  obtain ⟨_,_,rfl,kv0⟩ := cons_fields kv
  obtain ⟨_,_,rfl,kv1⟩ := cons_fields kv0
  obtain ⟨_,_,rfl,kv2⟩ := cons_fields kv1
  obtain ⟨_,_,rfl,kv3⟩ := cons_fields kv2
  obtain ⟨_,_,rfl,kv4⟩ := cons_fields kv3
  obtain ⟨_,_,rfl,kd0⟩ := cons_fields kd
  obtain ⟨_,_,rfl,kd1⟩ := cons_fields kd0
  obtain ⟨_,_,rfl,kd2⟩ := cons_fields kd1
  obtain ⟨_,_,rfl,kd3⟩ := cons_fields kd2
  cases List.map_eq_nil_iff.mp kv4
  cases List.map_eq_nil_iff.mp kd3
  rw [eqD] at memD
  simp at mem memD
  subst_vars
  cases ok
  rw [Protocol.render]
  exact ⟨⟨_,_,_,_,_,_,_,_⟩,rfl⟩

private theorem days_ok (ds : List Day) : fromJson? (toJson ds) = .ok ds := by
  apply Wire.list_roundtrip _ ds
  rintro ⟨n,x,y⟩
  rfl

private theorem normalized_initial {j k} (ok : Observation.initial j = .ok k) :
    ∃ (d : Json) (xs : List Day), j.getObjVal? "calendar" = .ok d ∧ fromJson? d = .ok xs ∧
      k = j.setObjVal! "calendar" (toJson (xs.mergeSort (fun x y => x.1 ≤ y.1))) := by
  unfold Observation.initial at ok
  repeat' first | obtain ⟨_,_,ok⟩ := ok_bind ok
                | split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨?_,_,?_,?_,rfl⟩
  all_goals try assumption

private theorem raw_calendar (v : Header) (m : String) (ds : List Day) :
    (v.raw m ds).getObjVal? "calendar" = .ok (toJson ds) := by rfl

private theorem sorted_header {v : Header} {m ds k} (ok : Observation.initial (v.raw m ds) = .ok k) :
    k = v.sorted m ds := by
  obtain ⟨_,_,read,decoded,rfl⟩ := normalized_initial ok
  rw [raw_calendar] at read
  cases read
  rw [days_ok] at decoded
  cases decoded
  rfl

/-- 限定为正式十字段初见，并且只要求首个初见的模组、规范日历读回正确。 -/
def Wire.PreservesHeader (a : Audience) (h : String) : Prop :=
  ∀ (xs : List Wire.Column) j v vs init m ds, xs.length = a.seats.length →
    (∀ x ∈ xs, ∃ head : Header, x.1 = head.sorted m ds) →
    (Wire.envelope a xs).compress = h → Json.parse h = .ok j →
    Wire.unpack a j = .ok (v :: vs) → v.getObjVal? "initial" = .ok init →
    init.getObjValAs? String "m" = .ok m ∧
    init.getObjValAs? (List Day) "calendar" = .ok (ds.mergeSort fun x y => x.1 ≤ y.1)

theorem FirstWitness.initial_fields {a h b w c r s t ls xs}
    (f : FirstWitness a h w c r s t ls)
    (input : board a h = .ok b) (wire : Wire.PreservesHeader a h) (days : RecoverDay.Stored r xs) :
    r.lookup "m" = some (.key "模组" b.m) ∧
      b.calendar = (xs.map RecoverDay.Entry.day).mergeSort (fun x y => x.1 ≤ y.1) := by
  obtain ⟨m,hm,_⟩ := RecoverPlan.recover f.valid
  have parse := (Casting.legal_iff c r).mpr ⟨f.decode,f.valid⟩
  have init := f.init
  rw [← SharedChecks.initRow_eq parse] at init
  have field := init_module init hm
  obtain ⟨cols,len,encoded,each,_⟩ := Wire.columns f.history
  obtain ⟨j,v,vs,_,i,hj,hu,_,hi,read,cal,_⟩ := Wire.read_fields input
  have publicDays := RecoverDay.public_calendar days parse f.init Reach.initial
  have same : ∀ x ∈ cols, ∃ head : Header, x.1 = head.sorted m (xs.map RecoverDay.Entry.day) := by
    intro x hx
    obtain ⟨seat,y,first,norm⟩ := each x hx
    rw [Cutoff.first_reach (replay_reach f.run)] at first
    obtain ⟨head,rfl⟩ := first_header field publicDays first
    exact ⟨head,sorted_header norm⟩
  obtain ⟨hmod,hcal⟩ := wire cols j v vs i m _ len same encoded hj hu hi
  exact ⟨by rw [Except.ok.inj (read.symm.trans hmod),hm],Except.ok.inj (cal.symm.trans hcal)⟩

theorem FirstWitness.modKey {a h b w c r s t ls} (f : FirstWitness a h w c r s t ls)
    (input : board a h = .ok b) (wire : Wire.PreservesHeader a h) :
    r.lookup "m" = some (.key "模组" b.m) := by
  obtain ⟨_,hx⟩ := RecoverDay.stored f.valid
  exact (f.initial_fields input wire hx).1

end Inverse.Opening
