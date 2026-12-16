-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Custody.Parts
import Vive.Compiler.Correspondence.Framed.PreparedReference

/-! Locate a logical call in its typed lexical schedule. For a retained
    scalar operand, follow the evaluated value through its snapshot and
    any preparation copy to the exact argument position. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)

/-- Locate a transfer before the call or result boundary. -/
@[inline] def Capture.actionAt (p : Frame.Order.Program) (first last : Nat) (take : Op → Bool) : Nat := Id.run do
  for i in [first:last] do
    if let some (.step op ..) := p.read i then
      if take op then return i
  return last

def Capture.copyAt (p : Frame.Order.Program) (first last : Nat) (src : Arg) (dst : Nat) (same := last) :=
  if src = .reg dst then same else Capture.actionAt p first last fun op => decide (Lifetime.Copy op src (.reg dst))

namespace Invocation

def input (p : Frame.Order.Program) (place : String) : InputAccess → Result (Arg × Lifetime.Mode)
  | none => (Capture.operand p.script place).map (·, .value)
  | some (kind,fields) => do
    let .reg root ← Capture.operand p.script place | throw "field operand requires storage"
    let (base,path) ← FieldLoan.locate p root fields kind
    return (.reg base, .selected kind path)

theorem input.selected (sample : input p place (some (kind,fields)) = .ok (arg,mode)) :
    ∃ owner base path, Capture.operand p.script place = .ok (.reg owner) ∧
      FieldLoan.locate p owner fields kind = .ok (base,path) ∧ arg = .reg base ∧ mode = .selected kind path := by
  obtain ⟨x,hit,rest⟩ := Result.bind_ok sample
  cases x with
  | lit _ => contradiction
  | reg i =>
    obtain ⟨⟨base,path⟩,part,eq⟩ := Result.bind_ok rest
    cases eq
    exact ⟨i,base,path,hit,part,rfl,rfl⟩

def Argument (i : Invocation) (sig : ChildForward.Signature) (name : String) (j slot : Nat) : Prop :=
  ∃ f, sig.formals[j]? = some f ∧ f.name = sig.operand name ∧ f.live = true ∧ i.args[j]? = some slot

/-- Resolve a live input once for all the checks on this invocation.
    Slot numbers come from the actual call, including shared children. -/
structure Positions (i : Invocation) (sig : ChildForward.Signature) where
  get : (name : String) → Result {p : Nat × Nat // i.Argument sig name p.1 p.2}

def positions (i : Invocation) (sig : ChildForward.Signature) : i.Positions sig :=
  let names := Analysis.Indexed.firstPositions sig.formals fun f => (f.name,f.live)
  let args := i.args.toArray
  ⟨fun name => do
    match h : names[(sig.operand name,true)]? with
    | none => throw s!"missing live input '{name}'"
    | some j =>
      match hit : args[j]? with
      | none => throw s!"missing input position {j} for '{name}'"
      | some slot =>
        return ⟨(j,slot), by
          rw [Analysis.Indexed.firstPositions_eq] at h
          obtain ⟨bound,marks,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
          obtain ⟨same,live⟩ := Prod.mk.inj (beq_iff_eq.mp marks)
          exact ⟨_,List.getElem?_eq_getElem bound,same,live,by simpa [args] using hit⟩⟩⟩

private def staging (r : InputRead) (s : Frame.Order.Program) (i : Invocation)
    (first : Nat) (saved : Arg) (actual : Nat) : Result (Arg × Nat × Nat × Nat) := do
  match r.middle? with
  | none => return (saved,actual,0,Capture.copyAt s first i.pc saved actual)
  | some (tmp,label) =>
    let .reg slot := saved | throw "projected actual requires storage"
    let head ← Capture.operand s.script tmp
    let pos ← Capture.lookup s.script label
    return (head,slot,i.pc-Capture.copyAt s pos i.pc saved actual,pos)

def resolve (s : Frame.Order.Program) (i : Invocation) (arg : NamedInput) (r : InputRead)
    (actual : Nat) : Result (Capture × Lifetime.Mode) := do
  let (src,mode) ← input s r.place r.access
  let saved ← Capture.operand s.script (r.saved arg)
  let first ← Capture.operationAt s.script r.first
  let (held,storage,offset,commit) ← staging r s i first saved actual
  return (⟨src,held,actual,storage,offset,first,commit⟩,mode)

theorem resolve_source (h : resolve s i arg r actual = .ok (c,mode)) :
    input s r.place r.access = .ok (c.value,mode) ∧ Capture.operationAt s.script r.first = .ok c.readAt ∧ c.destination = actual := by
  obtain ⟨⟨_,_⟩,src,rest⟩ := Result.bind_ok h
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  obtain ⟨_,at_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨_,_,_,_⟩,_,eq⟩ := Result.bind_ok rest
  cases eq
  exact ⟨src,at_,rfl⟩

def Holds (s : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (sig : ChildForward.Signature)
    (arg : NamedInput) :=
  ∃ pos slot, inv.Argument sig arg.formal pos slot ∧ ∀ r, arg.read? = some r →
    ∃ c mode, resolve s inv arg r c.destination = .ok (c,mode) ∧ c.Valid s q inv.pc mode ∧
      Prepared s q inv.pc slot c.destination (byReference s.script slot r.place r.access) ∧ Custody.Owned s q inv.pc slot r.place r.access ∧
      ∀ w ∈ inv.windows, w.position ≠ pos

private def checked (pcs : Frame.Order.Positions s q) (inv : Invocation) (sig : ChildForward.Signature)
    (positions : inv.Positions sig) (arg : NamedInput) : Result (PLift (Holds s q inv sig arg)) := do
  let ⟨(pos,slot),hit⟩ ← positions.get arg.formal
  match item : arg.read? with
  | none => return ⟨pos,slot,hit,by simp [item]⟩
  | some r =>
    let ref := byReference s.script slot r.place r.access
    let held ← if ref then do
      let .reg dst ← Capture.operand s.script (r.saved arg) | throw "a borrowed input requires storage"
      pure dst
    else pure slot
    match hc : resolve s inv arg r held with
    | .error e => throw e
    | .ok (c,mode) =>
      if valid : c.Valid s q inv.pc mode ∧ Prepared s q inv.pc slot c.destination ref ∧
          ∀ w ∈ inv.windows, w.position ≠ pos then
        let own ← Custody.check pcs inv.pc slot r.place r.access
        return ⟨pos,slot,hit,fun r' eq => by
          cases Option.some.inj (eq.symm.trans item)
          exact ⟨c,mode,by rwa [(resolve_source hc).2.2],valid.1,valid.2.1,own.down,valid.2.2⟩⟩
      else throw s!"operand '{arg.formal}' may change before invocation"

def all (pcs : Frame.Order.Positions s q) (inv : Invocation) (sig : ChildForward.Signature) (positions : inv.Positions sig) :
    (xs : List NamedInput) → Result (PLift (∀ arg ∈ xs, Holds s q inv sig arg)) :=
  Certification.all (checked pcs inv sig positions)

end Invocation
end Vive.Compiler.Correspondence.Framed
