import Rules.FriendlyGiftSafe
import Rules.FriendlyReviewMarker

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 7000
set_option maxHeartbeats 850000

def limit (v : V) : Bool :=
  match v with
  | .pair (.key sort name) (.pair _ (.pair _ (.pair _ (.pair _ (.many .seq _ gs))))) =>
    sort == "卡" && characterNames.contains name && decide (gs.length ≤ 2)
  | _ => false

theorem bounded : characters.all limit := by decide +kernel
def legalActor (a : V) := ∃ name ∈ characterNames, a = .key "卡" name
def shortGifts (a y : V) := ∀ k t xs, y = .many k t xs → xs.length ≤ 2 ∧ (xs ≠ [] → legalActor a)

theorem listed {lib s a env row acc out}
    (inTable : row ∈ characters)
    (matchesActor : eval lib s (("角色项",row)::("能力列",acc)::("发动卡",a)::env)
      ((v "角色项").first.eq (v "发动卡")) = .ok (.b true))
    (value : eval lib s (("角色项",row)::("能力列",acc)::("发动卡",a)::env)
      (charGifts (v "角色项")) = .ok out) : shortGifts a out := by
  have valid := List.all_eq_true.mp bounded _ inTable
  unfold limit at valid
  split at valid
  · rename_i sort name left right attrs meta ty gs
    simp [E.eq,E.first,v,eval.eq_4,eval.eq_2,eval.eq_5,List.lookup_cons,need,Bind.bind,
      Except.bind,Binary.apply,Unary.apply] at matchesActor
    simp [charGifts,E.second,v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,
      Except.bind,Unary.apply] at value
    simp at valid
    rw [← matchesActor,← value]
    intro k t xs eq
    cases eq
    exact ⟨valid.2,fun _ => ⟨name,valid.1.2,by rw [valid.1.1]⟩⟩
  · cases valid


def makeGift (a : V) (lib : Library) (s : Snapshot) (env : Row) := fun z row =>
  eval lib s (("角色项",row)::("能力列",z)::("发动卡",a)::env)
    (.cond ((v "角色项").first.eq (v "发动卡")) (charGifts (v "角色项")) (v "能力列"))

theorem from_table {rows : List V} {a lib s env k t xs} (seen : ∀ x ∈ rows, x ∈ characters)
    (run : List.foldlM (makeGift a lib s env) (.many .seq giftT []) rows = .ok (.many k t xs)) :
    xs.length ≤ 2 ∧ (xs ≠ [] → legalActor a) := by
  refine Agree.accumulates (shortGifts a) ?_ run ?_ _ _ _ rfl
  · intro k t xs e
    cases e
    simp
  · intro old x z hx ih e
    unfold makeGift at e
    obtain ⟨b,yes,output⟩ := Log.cond_value e
    cases b
    · simp only [Bool.false_eq_true,if_false,v,eval.eq_2,List.lookup_cons,need] at output
      change Except.ok old = Except.ok z at output
      cases output
      exact ih
    · exact listed (seen _ hx) yes output


def tableGift (rows : List V) := E.fold "角色项" "能力列"
    (.lit (.many .seq Constants.characterT rows)) (.empty .seq giftT)
    (.cond ((v "角色项").first.eq (v "发动卡")) (charGifts (v "角色项")) (v "能力列"))
theorem extract_table {rows : List V} {lib s env a k t xs} (sub : rows ⊆ characters)
    (run : eval lib s (("发动卡",a)::env) (tableGift rows) = .ok (.many k t xs)) :
    xs.length ≤ 2 ∧ (xs ≠ [] → legalActor a) := by
  rw [tableGift,eval.eq_8,eval.eq_1,E.empty,eval.eq_1] at run
  exact from_table (a := a) (lib := lib) (s := s) (env := env) (rows := rows) (fun _ h => sub h) run

theorem gift_limit {lib s env a k t xs}
    (run : eval lib s (("发动卡",a)::env) (giftList (v "发动卡")) = .ok (.many k t xs)) :
    xs.length ≤ 2 ∧ (xs ≠ [] → legalActor a) :=
  extract_table (lib := lib) (s := s) (a := a) (env := env) (rows := characters) (fun _ h => h) run

theorem limit_index {lib s env a gifts out x}
    (rows : eval lib s (("发动卡",a)::env) (giftList (v "发动卡")) = .ok gifts)
    (run : eval lib s (("本卡能力",gifts)::("发动卡",a)::env) (.un .range (v "本卡能力").size) =
      .ok out)
    (has : Has x out) : ∃ i, x = .n i ∧ i < 2 ∧ legalActor a := by
  rw [E.size,eval.eq_4,eval.eq_4,v,eval.eq_2,List.lookup_cons] at run
  change (do let y ← Unary.apply .len gifts; Unary.apply .range y) = .ok out at run
  obtain ⟨_,len,run⟩ := ok_bind run
  cases gifts <;> try contradiction
  case many k t xs =>
    cases len
    cases run
    obtain ⟨_,_,_,eq,m⟩ := has
    cases eq
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp m
    have hi := List.mem_range.mp hit
    obtain ⟨bound,legal⟩ := gift_limit rows
    exact ⟨i,rfl,Nat.lt_of_lt_of_le hi bound,legal (List.ne_nil_of_length_pos (by omega))⟩

theorem finite_offer {lib s q out l u}
    (run : eval lib s [("使用者及内调",q)] offered = .ok out) (has : Has (.pair l u) out) :
    ∃ a i data, u = (keyAt a i).pair data ∧ i < 2 ∧ legalActor a := by
  unfold offered at run
  obtain ⟨a,p1,r1,_,_,_,e1,m1⟩ := unpack run has
  rw [eval.eq_7] at e1
  obtain ⟨gifts,index,e1⟩ := ok_bind e1
  obtain ⟨ix,p2,r2,_,idx,valid,e2,m2⟩ := unpack e1 m1
  obtain ⟨i,rfl,small,legal⟩ := limit_index index idx valid
  rw [eval.eq_7] at e2
  obtain ⟨gift,_,e2⟩ := ok_bind e2
  obtain ⟨grant,next⟩ := yes_branch e2 m2
  obtain ⟨z,p3,r3,_,_,_,e3,m3⟩ := unpack next m2
  obtain ⟨params,p4,r4,input,call,inRows,e4,m4⟩ := unpack e3 m3
  rw [collect] at e4
  obtain ⟨later,p5,r5,_,_,_,e5,m5⟩ := unpack e4 m4
  obtain ⟨label,data,eq,render,info⟩ := joined (one_value e5 m5)
  cases eq

  obtain ⟨key,data,e,first,_⟩ := joined info
  have actual : key = keyAt a i := by
    simp [v,E.pair,inc,E.n,eval.eq_1,eval.eq_2,eval.eq_5,need,List.lookup_cons,Bind.bind,
      Except.bind,Pure.pure,Except.pure,Binary.apply] at first
    exact first.symm
  exact ⟨a,i,data,e.trans (by rw [actual]),small,legal⟩

def rendered (name : String) (i : Nat) (area later : String) (args : List V) :=
  V.pair (.key "文本" "友好") (.many .seq Casting.textT
    ([.key "文本" name,.key "文本" (toString i),.key "文本" area,.key "文本" later] ++ args))

theorem canonical {lib s env term u label}
    (shape : Typed u useT)
    (value : eval lib s env term = .ok u)
    (run : eval lib s env (renderUse term) = .ok label) :
    ∃ name i area later args, u = .pair (.pair (.key "卡" name) (.n i))
      (.pair (.key "区域" area) (.pair (.key "文本" later) (.many .seq Casting.textT args))) ∧
      label = rendered name i area later args := by
  obtain ⟨_,_,rfl,key,rest⟩ := typed_pair shape
  obtain ⟨_,_,rfl,who,index⟩ := typed_pair key
  obtain ⟨name,rfl⟩ := typed_key who
  obtain ⟨i,rfl⟩ := typed_nat index
  obtain ⟨_,_,rfl,whereAt,info⟩ := typed_pair rest
  obtain ⟨area,rfl⟩ := typed_key whereAt
  obtain ⟨_,_,rfl,when,args⟩ := typed_pair info
  obtain ⟨later,rfl⟩ := typed_key when
  obtain ⟨params,rfl,_⟩ := typed_many args
  refine ⟨name,i,area,later,params,rfl,?_⟩
  simp only [renderUse,act,E.pair,txt,E.key,E.first,E.second,E.cat,E.one,E.empty,text,
    fields,List.foldr_cons,List.foldr_nil,eval.eq_5,eval.eq_4,eval.eq_1,value] at run
  exact (Except.ok.inj run).symm

theorem rendered_inj {a b i j x y m n ps qs}
    (small : 1 ≤ i ∧ i ≤ 2) (small' : 1 ≤ j ∧ j ≤ 2)
    (same : rendered a i x m ps = rendered b j y n qs) :
    a = b ∧ i = j ∧ x = y ∧ m = n ∧ ps = qs := by
  simp [rendered] at same
  obtain ⟨rfl,c,rfl,rfl,rfl⟩ := same
  have ix : i = 1 ∨ i = 2 := by omega
  have jx : j = 1 ∨ j = 2 := by omega
  rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;>
    first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | exact False.elim ((by decide : toString 1 ≠ toString 2) c) |
      exact False.elim ((by decide : toString 2 ≠ toString 1) c)

def RowData (label u : V) := ∃ name i area later args, 1 ≤ i ∧ i ≤ 2 ∧
    u = .pair (.pair (.key "卡" name) (.n i))
      (.pair (.key "区域" area) (.pair (.key "文本" later) (.many .seq Casting.textT args))) ∧
    label = rendered name i area later args

theorem tags {lib s q out l u}
    (run : eval lib s [("使用者及内调",q)] offered = .ok out)
    (has : Has (.pair l u) out) (valid : Typed out (seqT choiceT)) : RowData l u := by
  obtain ⟨o⟩ := from_offer run has
  obtain ⟨a,n,data,descr,small,_⟩ := finite_offer run has
  obtain ⟨_,_,_,rfl,seen⟩ := has
  obtain ⟨vs,eq,all⟩ := typed_many valid
  cases eq
  obtain ⟨_,_,matchPair,_,typed⟩ := typed_pair (all _ seen)
  cases matchPair
  obtain ⟨name,i,z,post,ps,eq,tag⟩ := canonical typed o.info o.render
  have key := (V.pair.inj (eq.symm.trans descr)).1
  have ix := V.n.inj (V.pair.inj key).2
  exact ⟨name,i,z,post,ps,by omega,by omega,eq,tag⟩

theorem unique_use {l x y} (first : RowData l x) (second : RowData l y) : x = y := by
  obtain ⟨a,i,z,p,ps,lo,hi,rfl,left⟩ := first
  obtain ⟨b,j,w,q,qs,lo',hi',rfl,right⟩ := second
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := rendered_inj ⟨lo,hi⟩ ⟨lo',hi'⟩ (left.symm.trans right)
  rfl

end Rule.Friendly.Evidence.Gift
