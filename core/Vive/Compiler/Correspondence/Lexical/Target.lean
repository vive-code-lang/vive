-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bank
import Vive.Compiler.Correspondence.Lexical.Evaluate
import Vive.Compiler.Correspondence.Regions.Reference

/-! Inspect one instruction of the selected Reference worker. Every
    successor records its symbolic places and the facts of its edge.
    A known comparison needs only its reachable successor. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference
open Core.Reference.Machine (Span)

inductive Site where
  | here (pc : Nat)
  | stop (ok : Bool)
  deriving Inhabited, DecidableEq

def Site.target (q : CheckedProc) (slots : Slots) (m : Memory) : Site → Machine.Next
  | .here pc => .next ⟨q, pc, slots⟩ [] m
  | .stop ok => .stop (.returned ok slots) m

structure Node where
  site : Site
  state : State

def Node.here (pc : Nat) (s : State) : Node := ⟨.here pc,s⟩

def reached (q : CheckedProc) (pc : Nat) (v : Valuation) (slots : Slots) (child : Node) : Prop :=
  ∃ out, child.state.Valid v out q.decl.slots.length ∧ ∀ p policy m,
    Machine.advance p policy ⟨q,pc,slots⟩ [] m = .ok (child.site.target q out m)

structure Move (q : CheckedProc) (pc : Nat) (s : State) where
  children : List Node
  valid : ∀ {v slots}, s.Valid v slots q.decl.slots.length → ∃ c ∈ children, reached q pc v slots c

/-- A strict comparison bounds the left word by the upper bound of
    its right operand minus one. This applies to a captured endpoint. -/
private def State.smaller (s : State) (t : Test) : Test :=
  let u := (Limits.infer s.facts t.right).hi
  ⟨.atMost,t.left,.lit (UInt64.ofNat (min (2^64-1) u - 1))⟩

private def ascending (t : Test) := if t.relation = .greater then t.flip else t

private theorem ascend {t : Test} (hit : t.holds v) : (ascending t).holds v := by
  unfold ascending; split <;> first | exact Test.holds_flip hit | exact hit

def State.observe (s : State) (t : Test) :=
  if (ascending t).relation = .less then (s.assume t).assume (s.smaller (ascending t)) else s.assume t

theorem State.Valid.observe {s : State} {t : Test}
    (ok : s.Valid v slots width) (hit : t.holds v) : (s.observe t).Valid v slots width := by
  unfold State.observe; split
  · rename_i eq
    apply (ok.assume hit).assume
    have h := ascend hit
    simp only [Test.holds,eq,WordRelation.holds] at h
    have bound := (Limits.infer s.facts (ascending t).right).valid ok.facts
    have size := ((ascending t).right.eval v).toNat_lt
    simp only [State.smaller,Test.holds,WordRelation.holds,Term.eval,UInt64.toNat_ofNat']
    omega
  · exact ok.assume hit

namespace Move

variable {q : CheckedProc} {s : State}

def one (a : Node)
    (h : ∀ {v slots}, s.Valid v slots q.decl.slots.length → reached q pc v slots a) : Move q pc s :=
  ⟨[a],fun valid => ⟨a,List.mem_cons_self .., h valid⟩⟩

def choose (t : Test) (yes no : Node)
    (l : ∀ {v slots}, s.Valid v slots q.decl.slots.length → t.holds v → reached q pc v slots yes)
    (r : ∀ {v slots}, s.Valid v slots q.decl.slots.length → t.other.holds v → reached q pc v slots no) :
    Move q pc s :=
  match s.facts.decide? t with
  | some ⟨true,h⟩ => one yes fun hv => l hv ((h _ hv.facts).mpr rfl)
  | some ⟨false,h⟩ => one no fun hv => r hv (t.holds_other.mpr (mt (h _ hv.facts).mp Bool.false_ne_true))
  | none => ⟨[yes,no],fun {v} _ hv => by
      by_cases e : t.holds v
      · exact ⟨yes,by simp,l hv e⟩
      · exact ⟨no,by simp,r hv (t.holds_other.mpr e)⟩⟩

def jump (src : q.code[pc]? = some (.jump n)) : Move q pc s :=
  one (.here n s) (fun hv => ⟨_, hv, fun _ _ _ => by simp [Machine.advance,src,Node.here,Site.target,pure,Except.pure]⟩)

def stop (src : q.code[pc]? = some (.ret ok)) : Move q pc s :=
  one ⟨.stop ok,s⟩ (fun hv => ⟨_, hv, fun _ _ _ => by simp [Machine.advance,src,Site.target,pure,Except.pure]⟩)

private def room (q : CheckedProc) (dst : Nat) : Result (PLift (dst < q.decl.slots.length)) :=
  if ok : dst < q.decl.slots.length then .ok ⟨ok⟩ else .error "destination outside the frame"

private def word (dst : Nat) (val : Term) (next : Nat)
    (run : ∀ {v slots}, s.Valid v slots q.decl.slots.length → ∀ p policy m,
      Machine.advance p policy ⟨q,pc,slots⟩ [] m =
        .ok (.next ⟨q,next,slots.set! dst (some (.word (val.eval v)))⟩ [] m)) :
    Result (Move q pc s) := do
  let ok ← room q dst
  return one (.here next (s.put dst val)) (fun hv => ⟨_,hv.put ok.down val,run hv⟩)

def set (src : q.code[pc]? = some (.step (.set dst a) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  word dst x y (fun hv _ _ _ => by
    simp [Machine.advance,src,runOp,Bank.read hv.bank x',bind,Except.bind,pure,Except.pure])

def count (src : q.code[pc]? = some (.step (.countZeros side dst a) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  word dst (.count side x) y (fun hv _ _ _ => by
    simp [Term.eval,Machine.advance,src,runOp,Bank.read hv.bank x',bind,Except.bind,pure,Except.pure])

def binary (src : q.code[pc]? = some (.step (.bin op dst a b) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  let ⟨z,z'⟩ ← s.bank.operand b
  word dst (.binary op x z) y (fun hv _ _ _ => by
    simp [Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',bind,Except.bind,pure,Except.pure])

def compare (src : q.code[pc]? = some (.step (.cmp op a b) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  let ⟨z,z'⟩ ← s.bank.operand b
  let t := Test.ofCmp op x z
  let left := Node.here y (s.observe t)
  let right := Node.here n (s.observe t.other)
  return choose t left right
    (fun hv h => ⟨_,hv.observe h,fun _ _ _ => by
      have pass := (Test.holds_cmp op x z).mp h
      simp [left,Node.here,Site.target,Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',
        pass,bind,Except.bind,pure,Except.pure]⟩)
    (fun hv h => ⟨_,hv.observe h,fun _ _ _ => by
      have pass := mt (Test.holds_cmp op x z).mpr (t.holds_other.mp h)
      simp [right,Node.here,Site.target,Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',
        pass,bind,Except.bind,pure,Except.pure]⟩)

def select (src : q.code[pc]? = some (.step (.select op dst a b yes no) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  let ⟨z,z'⟩ ← s.bank.operand b
  let ⟨l,l'⟩ ← s.bank.operand yes
  let ⟨r,r'⟩ ← s.bank.operand no
  let val := selectValue s.facts (Test.ofCmp op x z) l r
  word dst val.val y (fun {v} _ hv _ _ _ => by
    have outcome := val.property v hv.facts
    simp only [Test.holds_cmp] at outcome
    cases cmp : op.eval (x.eval v) (z.eval v) <;>
      simp [Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',Bank.read hv.bank l',
        Bank.read hv.bank r',cmp,outcome,bind,Except.bind,pure,Except.pure])

def divide (src : q.code[pc]? = some (.step (.divmod d r a b) y n)) : Result (Move q pc s) := do
  let ⟨x,x'⟩ ← s.bank.operand a
  let ⟨z,z'⟩ ← s.bank.operand b
  let qIn ← room q d
  let rIn ← room q r
  let t : Test := ⟨.equal,z,.lit 0⟩
  let fail := Node.here n (s.assume t)
  let quo := Term.divide false x z
  let rem := Term.divide true x z
  let pass := Node.here y (((s.assume t.other).put d quo).put r rem)
  return choose t fail pass
    (fun hv h => ⟨_,hv.assume h,fun _ _ _ => by
      simp only [t,Test.holds,WordRelation.holds,Term.eval,UInt64.toNat_inj] at h
      simp [fail,Node.here,Site.target,Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',
        h,bind,Except.bind,pure,Except.pure]⟩)
    (fun hv h => ⟨_,((hv.assume h).put qIn.down quo).put rIn.down rem,fun _ _ _ => by
      have nz := t.holds_other.mp h
      simp only [t,Test.holds,WordRelation.holds,Term.eval,UInt64.toNat_inj] at nz
      simp [pass,quo,rem,div,Node.here,Site.target,Machine.advance,src,runOp,Bank.read hv.bank x',Bank.read hv.bank z',
        nz,bind,Except.bind,pure,Except.pure]⟩)

def clear (src : q.code[pc]? = some (.step (.clear dst) y n)) : Result (Move q pc s) := do
  let ok ← room q dst
  let after_ := {s with bank := s.bank.put dst .vacant}
  return one (s := s) (.here y after_) (fun {v} {slots} hv => ⟨slots.set! dst none,
    by
      dsimp [Node.here,after_]
      exact ⟨hv.facts,Bank.updated (cell := .vacant) (val := none) hv.bank (by rw [hv.size]; exact ok.down) rfl,by simpa using hv.size,hv.measured⟩,
    fun _ _ _ => by simp [Machine.advance,src,Node.here,Site.target,runOp,bind,Except.bind,pure,Except.pure]⟩)

def read (q : CheckedProc) (pc : Nat) (s : State) : Result (Move q pc s) :=
  match h : q.code[pc]? with
  | some (.jump _) => .ok (jump h)
  | some (.ret _) => .ok (stop h)
  | some (.step (.clear ..) ..) => clear h
  | some (.step (.set ..) ..) => set h
  | some (.step (.countZeros ..) ..) => count h
  | some (.step (.bin ..) ..) => binary h
  | some (.step (.cmp ..) ..) => compare h
  | some (.step (.select ..) ..) => select h
  | some (.step (.divmod ..) ..) => divide h
  | _ => .error s!"PC {pc} is outside the scalar region"

end Move

end Vive.Compiler.Correspondence.Lexical
