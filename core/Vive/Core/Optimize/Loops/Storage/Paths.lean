-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Arguments
import Vive.Core.IR.Program

namespace Vive.Core.Loops.Storage

abbrev Incoming := Nat × SSA.Exit

structure Paths where
  incoming : Array (List Incoming)
  returns : Array (Nat × Bool)

def Paths.index (p : CheckedProc) (fits : Array Bool) : Paths := Id.run do
  let mut incoming := Array.replicate p.code.size []
  let mut returns := #[]
  let live := p.graph.flow.get.toOption.map (·.live)
  for pc in [:p.code.size] do
    unless live.any (fun l => l[pc]!) do continue
    let ins := p.code[pc]!
    if let .ret ok := ins then returns := returns.push (pc,ok)
    for (dst,exit) in SSA.successors ins do
      -- A word load/store can refuse only on its bounds check. The earlier
      -- access pass may have certified this check and merged the two targets.
      if exit == .refusal && fits[pc]?.getD false &&
          (ins matches .step (.store ..) .. | .step (.load ..) ..) then continue
      incoming := incoming.modify dst ((pc,exit) :: ·)
  return ⟨incoming,returns⟩

def incomingValue (p : CheckedProc) (pc : Nat) (edge : Incoming) (v : SSA.Value) : SSA.Value :=
  if (match v with | .param h _ => h == pc | _ => false) then
    ((p.graph.edgeArguments (.from edge.1 edge.2)).lookup v).getD v
  else v

inductive Evidence (α : Type) where
  | established | unknown | prior (pc : Nat) (requirement : α)

/-- Check each distinct predecessor obligation once. Loops preserve a fact
when every entry establishes it and every traversed backedge preserves it. -/
def Paths.proveAll [BEq α] [Hashable α] (p : Paths) (requirements : List (Nat × α))
    (entry : α → Bool) (transfer : Nat → α → Incoming → Evidence α) : Bool := Id.run do
  let mut work := requirements
  let mut seen : Std.HashSet (Nat × α) := {}
  let mut remaining := 8*p.incoming.size+1
  while !work.isEmpty do
    let key :: rest := work | break
    work := rest
    if seen.contains key then continue
    if remaining == 0 then return false
    remaining := remaining-1
    seen := seen.insert key
    let (current,goal) := key
    if current == 0 && !entry goal then return false
    for e in p.incoming[current]! do
      match transfer current goal e with
      | .established => pure ()
      | .unknown => return false
      | .prior src before => work := (src,before) :: work
  return true

def Paths.prove [BEq α] [Hashable α] (p : Paths) (pc : Nat) (requirement : α)
    (entry : α → Bool) (transfer : Nat → α → Incoming → Evidence α) : Bool :=
  p.proveAll [(pc,requirement)] entry transfer

end Vive.Core.Loops.Storage
