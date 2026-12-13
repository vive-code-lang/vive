-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Literal
import Vive.Core.IR.LoanOrigin

namespace Vive.Core

/-- Immutable descriptors available in a local slot at procedure entry. -/
inductive ByteSource where
  | literal (value : ByteLiteral)
  | input (index : Nat)
  deriving Repr, Inhabited

/-- A physical formal can back a distinct body-visible binding. This identity
    survives specialization after the entry copy has already been emitted. -/
inductive FormalBinding where
  | value (source : String)
  | edit (source : String)
  | result (source : String)
  deriving Repr, Inhabited

def FormalBinding.name : FormalBinding → String
  | .value source | .edit source | .result source => source

structure Slot extends Field where
  binding : Option FormalBinding := none
  brand : Option Vive.Core.IR.FieldIdentity := none
  live : Bool := false
  origins : Option (LoanOrigin String) := none
  byteSource : Option ByteSource := none
  /-- Resolved from the declared type on every admission, including specialization. -/
  derivedForget : Option (List String) := none
  /-- Parent slot and field index in a product partition issued by the checker. -/
  placeHome : Option (Nat × Nat) := none
  deriving Repr, Inhabited

/-- Byte loans already carry their access mode in the type. -/
def Slot.methodMode (s : Slot) : MethodMode :=
  if !s.live then .output
  else if s.ty.byteCarrier != .mutbytes && (s.binding matches some (.edit _)) then .edit
  else .input

def Slot.roots (s : Slot) := (s.origins.map LoanOrigin.roots).getD []

def Slot.exactRoot? (s : Slot) := s.origins.bind LoanOrigin.exact?

def Slot.productRoots? (s : Slot) := s.origins.bind LoanOrigin.product?

def Slot.typeAt? (slots : Array Slot) (i : Nat) := slots[i]?.map (·.ty)

/-- Build one location per slot. A field's parent precedes it in the
    table, so both physical paths and loan labels use one forward pass. -/
@[inline] def Slot.indexHomes (slots : Array Slot) (root : Nat → α)
    (field : Array α → Nat → Nat → α) : Array α :=
  slots.foldl (fun xs s => xs.push <| match s.placeHome with
    | some (p,f) => field xs p f
    | none => root xs.size) (Array.emptyWithCapacity slots.size)

def Slot.addresses (slots : Array Slot) : Array (Nat × List Nat) :=
  Slot.indexHomes slots (fun i => (i,[])) fun xs p f =>
    let (r,path) := xs[p]!
    (r,path ++ [f])

def Slot.byteLiteral (slot : Slot) : Option ByteLiteral :=
  match slot.byteSource with | some (.literal b) => some b | _ => none

/-- An incoming shared reference cannot be rebound or consumed. Passing its
    pointer by value keeps the address and lifetime of the original object. -/
def Slot.sharedReferenceInput (s : Slot) : Bool :=
  s.live && s.origins.isNone && (s.ty matches .ref _)

def Slot.captured (s : Slot) := s.byteSource matches some (.input _)

/-- A shared descriptor may be captured again without widening its
    authority or changing its element layout. -/
def Slot.sharedViewInput (s : Slot) := s.live && s.ty.isSharedView

def ByteSource.admitted (args : List Slot) (ty : Ty) : ByteSource → Bool
  | .literal lit => ty == .bytes && lit.linked.all (fun (_,size) => size > 0)
  | .input i => args[i]?.any fun s => s.sharedViewInput && s.ty == ty

theorem ByteSource.captured (legal : (ByteSource.input i).admitted args ty) :
    ∃ s, args[i]? = some s ∧ s.ty = ty ∧ s.live ∧ s.ty.isView := by
  cases hit : args[i]? <;> simp [ByteSource.admitted,Slot.sharedViewInput,Ty.isSharedView,hit] at legal
  exact ⟨_,rfl,legal.2,legal.1.1,legal.1.2.1⟩

theorem ByteSource.view (legal : ByteSource.admitted args ty src) : ty.isView := by
  cases src with
  | literal b =>
    have raw := beq_iff_eq.mp (Bool.and_eq_true_iff.mp legal).1
    rw [raw]
    rfl
  | input i =>
    obtain ⟨_,_,same,_,view⟩ := ByteSource.captured legal
    exact same ▸ view

/-- Initially vacant formals keep their original parameter indices. -/
def vacantParams (args : List (Slot × Nat)) := args.filter fun (s, _) => !s.live

end Vive.Core
