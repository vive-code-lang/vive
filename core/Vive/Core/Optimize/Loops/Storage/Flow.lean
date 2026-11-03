-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Probe

namespace Vive.Core.Loops.Storage

abbrev Incoming := Nat × SSA.Exit

private structure Edges where
  incoming : Array (List Incoming)
  returns : Array (Nat × Bool)

private def index (p : CheckedProc) (fits : Array Bool) : Edges := Id.run do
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

structure Procedure where
  body : CheckedProc
  private edges : Thunk Edges
  probe : Option Probe

def Procedure.ofBody (p : CheckedProc) (callReadsOnly : String → Bool) (fits : Array Bool := #[]) : Procedure :=
  ⟨p,Thunk.mk fun _ => index p fits,Probe.find? p callReadsOnly⟩

def Procedure.incoming (p : Procedure) := p.edges.get.incoming
def Procedure.returns (p : Procedure) := p.edges.get.returns

abbrev Program := Std.HashMap String Procedure

def touches (op : Op) (slot : Nat) : Bool :=
  op.foldOperands false (fun seen role i => seen || (i == slot && role != .read && role != .address))
    (fun seen _ => seen)

def valueOf : SSA.Word → Option SSA.Value
  | .literal n => some (.literal n)
  | .use v => some v
  | .load _ => none

def inputOf : SSA.Binding → Option SSA.Value
  | .value _ v .. => v
  | .place _ => none

def outputOf (ok : Bool) : SSA.Binding → Option SSA.Value
  | .value _ _ yes no => if ok then yes else no
  | .place _ => none

def incomingValue (p : CheckedProc) (pc : Nat) (edge : Incoming) (v : SSA.Value) : SSA.Value :=
  if (match v with | .param h _ => h == pc | _ => false) then
    (p.graph.arguments[SSA.Edge.from edge.1 edge.2]?.bind (fun values => values.lookup v)).getD v
  else v

inductive Evidence (α : Type) where
  | established | unknown | prior (pc : Nat) (requirement : α)

/-- Check each distinct predecessor obligation once. Loops preserve a fact
when every entry establishes it and every traversed backedge preserves it. -/
def Procedure.prove [BEq α] [Hashable α] (p : Procedure) (pc : Nat) (requirement : α)
    (entry : α → Bool) (transfer : Nat → α → Incoming → Evidence α) : Bool := Id.run do
  let mut work := [(pc,requirement)]
  let mut seen : Std.HashSet (Nat × α) := {}
  let mut remaining := 8*p.body.code.size+1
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

/-- A result is fresh when every reaching definition initializes it or
forwards a fresh result. -/
private partial def zeroAt (program : Program) (p : Procedure) (pc slot : Nat) (zeroCapacity : Bool)
    (calls : List String) : Bool := p.prove pc slot (fun _ => false) fun _ i (src,exit) => Id.run do
    let earlier := Evidence.prior src i
    if exit == .preflight then return earlier
    match p.body.code[src]! with
    | .step op .. => match op with
      | .sinit d n | .alloc d n =>
        if d != i then return earlier
        return if exit == .success && (!zeroCapacity || n == .lit 0) then .established else .unknown
      | .move origin dst =>
        return if dst == i then .prior src origin else if origin == i then .unknown else earlier
      | .call name _ args _ =>
        if !args.contains i then return earlier
        if args.count i != 1 || calls.contains name then return .unknown
        let some q := program[name]? | return .unknown
        if q.body.decl.foreignSymbol.isSome then return .unknown
        let formal := args.idxOf i
        let ends := q.returns.filter (fun (_,ok) => ok == (exit == .success))
        return if !ends.isEmpty && ends.all (fun (ret,_) => zeroAt program q ret formal zeroCapacity (name :: calls))
          then .established else .unknown
      | _ => return if touches op i then .unknown else earlier
    | _ => return earlier

def zero (program : Program) (p : Procedure) (pc slot : Nat) (zeroCapacity := false) :=
  zeroAt program p pc slot zeroCapacity [p.body.decl.name]

structure Pair where
  cells : Nat
  words : Nat
  mask : SSA.Value
  deriving BEq, Hashable, Inhabited, Repr

def Pair.edge (pair : Pair) (p : CheckedProc) (pc : Nat) (e : Incoming) : Pair :=
  {pair with mask := incomingValue p pc e pair.mask}

def Pair.moved (pair : Pair) (src dst : Nat) : Option Pair := do
  guard (pair.cells != src && pair.words != src)
  return { pair with
    cells := if pair.cells == dst then src else pair.cells
    words := if pair.words == dst then src else pair.words }

def fieldPair (s : Schema) (fields : List SSA.Binding) (unpacking : Bool) : Option Pair := do
  let mask ← fields[s.mask]?
  return ⟨(← fields[s.cells]?).home,(← fields[s.words]?).home,
    ← if unpacking then outputOf true mask else inputOf mask⟩

def slotTy (p : CheckedProc) (slot : Nat) := (p.decl.slots[slot]?).map (·.ty)

end Vive.Core.Loops.Storage
