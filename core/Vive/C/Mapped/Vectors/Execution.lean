-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Access
import Vive.C.Resources.Execute
import Vive.C.Resources.Transfer.Actions

/-! A worker starts a vector without allocating its spare elements.
Physical requests carry byte counts and symbolic pointer identities,
while the invocation’s budget counts held element slots. -/
namespace Vive.C.Mapped.Vectors

open Body (Cells Point put)
open Owners (Ledger Allocator)
open Resources (Storage Allocation)
open Resources.Growth (Answer Reallocator)

def fetch (cells : Cells) (i : Nat) : Option Dense := do
  let .vector v ← cells i | none
  return v

def provider (alloc : Allocator) (l : Ledger) (count : Nat) : Reallocator := fun _ _ =>
  if alloc l .reallocate count then some l.attempts else none

def account (l : Ledger) (delta : Nat) (answer : Answer) : Ledger :=
  {l with
    attempts := if delta = 0 then l.attempts else l.attempts+1
    held := if answer.published.isSome then l.held+delta else l.held
    events := answer.request.elim l.events fun r => l.events.push (.resize r)}

def credit (l : Ledger) (returned : Nat) := {l with held := l.held-returned}

def shrink (api : Library) (alloc : Allocator) (book : Ledger) (cells : Cells)
    (src : Nat) (floor : Vive.Core.IR.Arg) (yes no : String) : Option (Point × Ledger) := do
  let b ← fetch cells src
  let n ← Body.word cells floor
  let size := Resources.Contraction.target b.storage n
  let outcome ← api.shrink (provider alloc book size) b.storage n
  let publish (s : Storage) := Point.mk yes (Body.put cells src (.vector {b with storage := s}))
  match outcome with
  | .retained => return (⟨yes,cells⟩,book)
  | .cleared r a => return (publish r,Resources.freeStorage book a)
  | .relocated answer =>
    let charged := account book size answer
    match answer.published with
    | none => return (⟨no,cells⟩,charged)
    | some r => return (publish r,credit charged b.storage.capacity)

def Range.mode (r : Range) := if r.dest.isSome then Resources.Transfer.Mode.copy else .extend

def Range.input (r : Range) (cells : Cells) (storage : Storage) : Option Resources.Transfer.Input := do
  let first ← Body.word cells r.first
  let stop ← Body.word cells r.stop
  let dest ← Body.word cells (r.dest.getD (.lit 0))
  return ⟨first,stop,dest,storage⟩

def Dense.updated (b : Dense) (e : Resources.Transfer.Effect) :=
  Dense.mk {b.storage with len := e.len} (e.apply b.values)

def finish (api : Library) (l : Ledger) (s : Cells) (src : Nat) (next : String) : Option (Point × Ledger) := do
  let (r,allocation) ← api.drop (← fetch s src).storage
  return (⟨next,Body.put s src (.vector ⟨r,#[]⟩)⟩,Resources.freeStorage l allocation)

def Operation.execute (api : Library) (alloc : Allocator) (l : Ledger) (s : Cells) :
    Operation → Option (Point × Ledger)
  | .init dst count yes no => do
    let n ← Body.word s count
    let answer ← api.init (provider alloc l n.toNat) n
    let book := account l n.toNat answer
    match answer.published with
    | none => return (⟨no,s⟩,book)
    | some r => return (⟨yes,Body.put s dst (.vector ⟨r,#[]⟩)⟩,book)
  | .exchange d i other yes no => do return (← edit s d (← fetch s d) i other yes no,l)
  | .within dst interval yes no => do
    let b ← fetch s dst
    let input ← interval.input s b.storage
    let ans ← api.within interval.mode input
    match ans with
    | none => return (⟨no,s⟩,l)
    | some e => return (⟨yes,Body.put s dst (.vector (b.updated e))⟩,l)
  | .shrink dst n yes no => Vectors.shrink api alloc l s dst n yes no
  | .reserve dst count yes no => do
    let b ← fetch s dst
    let n ← Body.word s count
    let delta := n.toNat-b.storage.capacity
    let answer ← api.reserve (provider alloc l delta) b.storage n
    let book := account l delta answer
    match answer.published with
    | none => return (⟨no,s⟩,book)
    | some r =>
      let cells := if answer.request.isSome then Body.put s dst (.vector {b with storage := r}) else s
      return (⟨yes,cells⟩,book)
  | .capacity dst src next => do
    let b ← fetch s src
    return (⟨next,Body.put s dst (.word b.storage.capacity.toUInt64)⟩,l)
  | .put src elem yes no => do
    let b ← fetch s src
    if b.storage.len ≥ b.storage.capacity then return (⟨← no,s⟩,l)
    let x ← Body.word s (.reg elem)
    return (⟨yes,Body.put s src (.vector (b.push x))⟩,l)
  | .take src elem yes no => do
    let b ← fetch s src
    if b.storage.len = 0 then return (⟨← no,s⟩,l)
    let x ← b.values[b.storage.len-1]?
    return (⟨yes,Body.put (Body.put s src (.vector b.pop)) elem (.word x)⟩,l)
  | .releaseEmpty src yes no => do
    if no.isSome && (← fetch s src).storage.len != 0 then return (⟨← no,s⟩,l)
    finish api l s src yes
  | .drop src _ next => finish api l s src next

end Vive.C.Mapped.Vectors
