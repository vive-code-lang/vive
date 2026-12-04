-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Public
import Vive.C.Mapped.Vectors.Execution

/-! Execute modelled C worker labels with a private owner ledger.
An omitted bound leaves an invalid subscript undefined. Reads of
uninitialized words are undefined, including allocator contents
for which the overwrite helper supplies no initialization. -/
namespace Vive.C.Mapped.Owners

open Body (Space Cells Point Block)

def buffer (s : Cells) (i : Nat) : Option Buffer := do
  let .owner b ← s i | none
  return b

def put (s : Cells) (i : Nat) (b : Buffer) := Body.put s i (.owner b)

def Operation.execute (api : Helpers) (alloc : Allocator) (l : Ledger) (s : Cells) :
    Operation → Option (Point × Ledger)
  | .vector op => op.execute api.vector alloc l s
  | .allocate mode dst words yes no => do
    let n ← Body.word s words
    let (issued,l) ← api.new alloc l mode.flavor n
    match issued with
    | none => return (⟨no,s⟩,l)
    | some b =>
      guard (mode.valid n.toNat)
      return (⟨yes,put s dst (mode.apply b)⟩,l)
  | .fromWords dst items yes no => do
    let data ← items.toArray.mapM (Body.word s)
    let (issued,l) ← api.from_ alloc l items.length.toUInt64 data
    match issued with
    | none => return (⟨no,s⟩,l)
    | some b => return (⟨yes,put s dst b⟩,l)
  | .store src index x yes no => do
    let b ← buffer s src
    let idx := (← Body.word s index).toNat
    if idx ≥ b.data.size then return (⟨← no,s⟩,l)
    let v ← Body.word s x
    let updated := {b with data := b.data.set! idx (some v)}
    return (⟨yes,put s src updated⟩,l)
  | .load dst src index yes no => do
    let b ← buffer s src
    let idx := (← Body.word s index).toNat
    if idx ≥ b.data.size then return (⟨← no,s⟩,l)
    let v ← b.data[idx]?.join
    return (⟨yes,Body.put s dst (.word v)⟩,l)
  | .drop src next => do
    let (b,l) ← api.drop l (← buffer s src)
    return (⟨next,put s src b⟩,l)

abbrev State := Body.State × Ledger

def step (api : Helpers) (alloc : Allocator) (words : Scalar.Helpers) (m : Space) (defs : Body.Unit)
    (w : Body.Function) (point : Point) (stack : List Body.Saved) (l : Ledger) : State :=
  match w.fetch point.label with
  | some (.owner op) => match op.execute api alloc l point.cells with
    | none => (.undefined,l)
    | some (next,l) => (.running w next stack,l)
  | _ => (Body.step m defs w point stack words,l)

def run (api : Helpers) (alloc : Allocator) (words : Scalar.Helpers) (m : Space) (defs : Body.Unit) :
    Nat → State → State
  | n+1,(.running w pt stack,l) => run api alloc words m defs n (step api alloc words m defs w pt stack l)
  | _,s => s

def invoke (api : Helpers) (alloc : Allocator) (words : Scalar.Helpers) (m : Space) (texts : List String)
    (name : String) (cells : Cells) (fuel : Nat) :=
  let defs := Body.parseUnit texts
  run api alloc words m defs fuel (Body.start defs name cells,{})

def wrapper (view : Wrapper) (texts : List String) (ranges : Views.Helpers) (heap : Heap) (space : Space)
    (caller : Scalar.Store) (api : Helpers) (alloc : Allocator) (words : Scalar.Helpers) (fuel : Nat) :
    Scalar.TupleResult × Ledger :=
  match evaluate view.footprints ranges heap view.checks.sequence with
  | none => (.undefined,{})
  | some false => (view.refusal caller,{})
  | some true =>
    let (state,l) := invoke api alloc words space texts view.call.target (view.cells heap) fuel
    (view.observe heap caller state,l)

end Vive.C.Mapped.Owners
