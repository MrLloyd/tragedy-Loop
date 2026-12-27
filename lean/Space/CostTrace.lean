import Space.CostExpand

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

/-- 只投影静态控制，保留真实输入、事件和每个续点。 -/
inductive Prompt where
  | auto | pick | draw | words | pairs
  deriving DecidableEq, Repr

def prompt : Offer → Prompt
  | .auto => .auto
  | .select .. => .pick
  | .draw .. => .draw
  | .words .. => .words
  | .matchRows .. => .pairs

def Prompt.fits : Prompt → Label → Prop
  | .auto,l => l = automatic
  | .pick,l => ∃ g v, g ≠ [] ∧ l = ⟨.pick g,[v]⟩
  | .draw,l => ∃ v, l = ⟨.draw,[v]⟩
  | .words,l | .pairs,l => ∃ g, g ≠ [] ∧ l.mode = .pick g

private theorem bound_input {lib snap env offer mode dom binding row v}
    (run : bindOffer lib snap env offer = .ok (mode,dom,binding))
    (has : mode ≠ .pick []) (bound : bindValues binding row = .ok v) :
    (prompt offer).fits ⟨mode,row⟩ := by
  cases offer with
  | auto =>
    cases run
    cases row with
    | nil => rfl
    | cons => contradiction
  | draw =>
    simp only [bindOffer] at run
    obtain ⟨a,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    cases run
    match row with
    | [] | _::_::_ => contradiction
    | [x] => exact ⟨x,rfl⟩
  | select =>
    simp only [bindOffer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨g,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    cases run
    match row with
    | [] | _::_::_ => contradiction
    | [x] => exact ⟨g,x,fun h => has (congrArg Mode.pick h),rfl⟩
  | words =>
    simp only [bindOffer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨g,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    cases run
    exact ⟨g,fun h => has (congrArg Mode.pick h),rfl⟩
  | matchRows =>
    simp only [bindOffer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨g,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := ok_bind run
    split at run <;> try contradiction
    cases run
    exact ⟨g,fun h => has (congrArg Mode.pick h),rfl⟩

private theorem resolved_offer {p s f tail n} (run : resolve p s f tail = .ok n) :
    n.node ∈ p.nodes ∧ n.node.key = f.address ∧ n.tail = tail ∧ n.mode ≠ .pick [] ∧
    bindOffer p.library (restrict p.schema n.node.point (snapshot s)) f.env n.node.offer =
      .ok (n.mode,n.dom,n.binding) := by
  unfold resolve at run
  obtain ⟨bs,filtering,h⟩ := ok_bind run
  obtain ⟨node,single,h⟩ := ok_bind h
  have hit := List.mem_filter.mp (filter_subset filtering (unique_mem single))
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨m,d,b⟩,chosen,h⟩ := ok_bind h
  simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i nonempty
  split at h <;> try contradiction
  cases h
  exact ⟨hit.1,beq_iff_eq.mp hit.2,rfl,fun e => nonempty (beq_iff_eq.mpr e),chosen⟩

theorem normalized_offer {p s n} (run : normalize p s = .ok (some n)) :
    ∃ f, s.pc = .live (.run f) n.tail ∧ n.node ∈ p.nodes ∧ n.node.key = f.address ∧
      n.mode ≠ .pick [] ∧ bindOffer p.library (restrict p.schema n.node.point (snapshot s)) f.env
        n.node.offer = .ok (n.mode,n.dom,n.binding) := by
  cases pc : s.pc with
  | finish => simp [normalize,pc] at run
  | live w ws =>
    cases w with
    | together | resume => simp [normalize,pc] at run
    | run f =>
      cases e : resolve p s f ws with
      | error => simp [normalize,pc,Except.map,e] at run
      | ok r =>
        simp [normalize,pc,Except.map,e] at run
        subst r
        obtain ⟨hn,hk,ht,hm,hb⟩ := resolved_offer e
        exact ⟨f,by rw [ht],hn,hk,hm,hb⟩

theorem executed_event {p s n l u} (run : execute p s n l = .ok u) :
    ∃ v ms, bindValues n.binding l.values = .ok v ∧
      u.log = s.log ++ [⟨l,ms,u.now,u.pc⟩] := by
  unfold execute at run
  obtain ⟨v,hit,h⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨ms,_,h⟩ := ok_bind h
  cases h
  exact ⟨v,ms,hit,rfl⟩

end Rule.Space.Cost

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

inductive Target where
  | jump (key : String)
  | done
  | nested
  deriving DecidableEq, Repr

def target : Machine.Exit → Target
  | .push (.unit ⟨key,[]⟩) => .jump key
  | .endGame .. => .done
  | _ => .nested

def pcAt (key : String) : Cursor := .live (.run ⟨key,[]⟩) []

def Target.holds (tail : List Work) : Target → Cursor → Prop
  | .jump k,pc => pc = .live (.run ⟨k,[]⟩) tail
  | .done,pc => ∃ w ws, pc = .finish w ws
  | .nested,_ => True

private theorem transfer_target {lib snap env tail out pc}
    (run : Machine.transfer lib snap env tail out = .ok pc) :
    (target out).holds tail pc := by
  match out with
  | .push (.unit ⟨k,[]⟩) => cases run; rfl
  | .endGame _ =>
    rw [Machine.transfer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨seats,_,run⟩ := ok_bind run
    cases seats with
    | nil => contradiction
    | cons w ws => cases run; exact ⟨w,ws,rfl⟩
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => trivial

structure Arc where
  source : String
  input : Prompt
  dest : Target
  deriving DecidableEq, Repr

def graph (p : Program) : List Arc :=
  p.nodes.flatMap fun n => n.effect.exits.map fun e => ⟨n.key,prompt n.offer,target e.2⟩

/-- 初始状态与逐步事件原样保留，不在归纳中额外要求投影成立。 -/
inductive Tape (arcs : List Arc) (start : Cursor) : List Event → Cursor → Prop where
  | nil : Tape arcs start [] start
  | snoc {hist f tail input dest ev} :
    Tape arcs start hist (.live (.run f) tail) →
    ⟨f.address,input,dest⟩ ∈ arcs →
    input.fits ev.label →
    dest.holds tail ev.next →
    Tape arcs start (hist ++ [ev]) ev.next

theorem tape_step {p s l u start} (past : Tape (graph p) start s.log s.pc)
    (edge : Machine.step p s l = .ok u) : Tape (graph p) start u.log u.pc := by
  obtain ⟨n,resolved,legal,run⟩ := Machine.edge_iff.mp edge
  obtain ⟨f,pc,mem,key,has,bind⟩ := normalized_offer resolved
  obtain ⟨g,out,env,exit,transfer⟩ := exit_used run
  obtain ⟨v,ms,bound,recEq⟩ := executed_event run
  have fits := bound_input bind has bound
  rw [← Machine.single_mode n legal] at fits
  rw [pc] at past
  rw [recEq]
  exact .snoc past (List.mem_flatMap.mpr ⟨n.node,mem,
    List.mem_map.mpr ⟨(g,out),exit,by simp [key]⟩⟩) fits (transfer_target transfer)

theorem reach_tape {p initial s} (empty : initial.log = [])
    (reachable : Reach p initial s) : Tape (graph p) initial.pc s.log s.pc := by
  induction reachable with
  | initial => rw [empty]; exact .nil
  | extend _ edge past => exact tape_step past edge

/-- 静态图没有附加工作项时，每一条可达前缀的栈严格为空。 -/
def Flat (arcs : List Arc) := ∀ edge ∈ arcs, edge.dest ≠ .nested

def Plain (pc : Cursor) := (∃ k, pc = pcAt k) ∨ ∃ w ws, pc = .finish w ws

theorem tape_plain {arcs k hist pc} (flat : Flat arcs)
    (tape : Tape arcs (pcAt k) hist pc) : Plain pc := by
  induction tape with
  | nil => exact .inl ⟨_,rfl⟩
  | @snoc hist f tail input dest ev _ mem _ landed ih =>
    rcases ih with ⟨key,eq⟩|⟨_,_,eq⟩
    · cases eq
      cases dest with
      | jump a => exact .inl ⟨a,landed⟩
      | done => exact .inr landed
      | nested => exact False.elim (flat _ mem rfl)
    · contradiction

def sources (arcs : List Arc) (k : String) : List (String × Prompt) :=
  (arcs.filter fun e => e.dest == .jump k).map fun e => (e.source,e.input)

theorem tape_incoming {arcs k hist a} (flat : Flat arcs)
    (tape : Tape arcs (pcAt k) hist (pcAt a)) :
    (a = k ∧ hist = []) ∨
    ∃ xs ev b m, hist = xs ++ [ev] ∧ ev.next = pcAt a ∧ Tape arcs (pcAt k) xs (pcAt b) ∧
      (b,m) ∈ sources arcs a ∧ m.fits ev.label := by
  generalize eq : pcAt a = pc at tape
  cases tape with
  | nil => cases eq; exact .inl ⟨rfl,rfl⟩
  | @snoc xs f tail input dest ev past mem fit landed =>
    rcases tape_plain flat past with ⟨b,old⟩|⟨_,_,old⟩
    · cases old
      cases dest with
      | jump z =>
        have aligned : pcAt a = pcAt z := eq.trans landed
        cases aligned
        exact .inr ⟨xs,ev,b,input,rfl,rfl,past,List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨mem,by simp⟩,rfl⟩,fit⟩
      | done => obtain ⟨_,_,ended⟩ := landed; have bad := eq.trans ended; contradiction
      | nested => exact False.elim (flat _ mem rfl)
    · contradiction

end Rule.Space.Cost
