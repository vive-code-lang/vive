import Vive.C.Statement
import Vive.SystemViewCheck

/-! System view bodies contain a finite, data-independent tree of accesses.
    Lower its checked leaves in source order. The only input-dependent decision
    is whether the entire view fits in the owner's allocation. -/
namespace Vive.NativeViews

open Vive.Memory Vive.System

def events (p : Memory.Program) := p.events (rootView (requiredCells p))

/-- Interpreted target accesses have a native word and offset, no allocation
    identity or loan at runtime. A view load has no observable result. -/
inductive Access where
  | load (offset : Nat)
  | store (offset : Nat) (value : UInt64)
deriving DecidableEq, Repr

def lowerEvent (e : Event) : Access :=
  match e.action with
  | .load => .load e.addr.2
  | .store value => .store e.addr.2 value.toUInt64

def lower (p : Memory.Program) := (events p).map lowerEvent

private def Access.emit (cells : String) : Access → String
  | .load i => s!"(void){cells}[UINT64_C({i})];"
  | .store i v => s!"{cells}[UINT64_C({i})] = UINT64_C({v});"

def emitCells (cells length : String) (yes no : Nat) (body : Memory.Program) : List C.Statement := Id.run do
  let needed := requiredCells body
  if !viewStructuralOK body || needed ≥ 2^64 then return [C.go no]
  let guard := if needed = 0 then [] else [s!"if ({length} < UINT64_C({needed})) " ++ C.go no]
  return guard ++ (lower body).map (C.Statement.text ∘ Access.emit cells) ++ [C.go yes]

def emit (slot yes no : Nat) (body : Memory.Program) :=
  emitCells s!"r[{slot}].v.owner.cells" s!"r[{slot}].v.owner.length" yes no body

end Vive.NativeViews
