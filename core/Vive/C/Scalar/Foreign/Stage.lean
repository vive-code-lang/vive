-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.State
import Vive.C.Scalar.Foreign.Handler

/-! A provider sees ordered word arguments and vacant output positions.
    It can mutate its host state and write some of the output cells.
    The adapter loads exactly the staged cells referenced on the taken
    branch. A read of an unwritten stage is undefined. -/
namespace Vive.C.Scalar.Foreign

abbrev Words := Array (Option UInt64)

structure Reply where
  ok : Bool
  stages : Words
  deriving Repr, DecidableEq

/-- Terminating responses of a synchronous external C function. The
    abstract state includes effects visible outside the caller frame. -/
abbrev Host (σ : Type) (A : Type := Words) (R : Type := Reply) := String → A → σ → R → σ → Prop

def read (params : Store) (i : Nat) : Option UInt64 := do
  let cell ← params i
  let n ← cell.contents
  guard (cell.ty = .u64 ∧ CType.u64.Fits n)
  return UInt64.ofNat n.toNat

def Handler.inputs (h : Handler) (params : Store) : Words :=
  (h.operands.map fun slot => slot.bind (read params)).toArray

def Handler.capture (h : Handler) (params : Store) : Option Words :=
  if ∀ i ∈ h.operands.filterMap id, (read params i).isSome then some (h.inputs params) else none

def Reply.get (r : Reply) (j : Nat) := (r.stages[j]?).join

def Handler.updated (h : Handler) (params : Store) (r : Reply) : Store :=
  fun i => match (h.writes r.ok).lookup i with
    | none => params i
    | some j => (r.get j).map fun x => ⟨.u64,some x.toNat,true⟩

def Handler.valid (h : Handler) (params : Store) (r : Reply) :=
  ∀ pair ∈ h.writes r.ok, (params pair.1).any (fun v => v.writable && v.ty == .u64) ∧ (r.get pair.2).isSome

instance : Decidable (Handler.valid h params r) := by unfold Handler.valid; infer_instance

def Handler.finish (h : Handler) (params : Store) (reply : Reply) : Option Store :=
  if h.valid params reply then some (h.updated params reply) else none

structure Request where
  symbol : String
  arguments : Words
  release : Reply → Option Store

def Handler.request (h : Handler) (params : Store) : Option Request := do
  return ⟨h.symbol,← h.capture params,h.finish params⟩

def request (texts : List String) (symbol : String) (params : Store) : Option Request := do
  (← resolve texts symbol).request params

/-- Invoke the parsed adapter with a synchronous host implementation. -/
def invoke (texts : List String) (symbol : String) (params : Store) (host : String → Words → Reply) :
    Option (Bool × Store) := do
  let req ← request texts symbol params
  let r := host req.symbol req.arguments
  return (r.ok, ← req.release r)

end Vive.C.Scalar.Foreign
