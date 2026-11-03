-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Probe

namespace Vive.Core.Loops.Storage

structure Procedure where
  body : CheckedProc
  private paths : Thunk Paths
  probe : Option Probe

def Procedure.ofBody (p : CheckedProc) (callReadsOnly : String → Bool) (fits : Array Bool := #[]) : Procedure :=
  let paths := Thunk.mk fun _ => Paths.index p fits
  ⟨p,paths,Probe.find? p callReadsOnly paths⟩

def Procedure.incoming (p : Procedure) := p.paths.get.incoming
def Procedure.returns (p : Procedure) := p.paths.get.returns

def Procedure.prove [BEq α] [Hashable α] (p : Procedure) := @Paths.prove α _ _ p.paths.get

abbrev Program := Std.HashMap String Procedure

def touches (op : Op) (slot : Nat) : Bool :=
  op.foldOperands false (fun seen role i => seen || (i == slot && role != .read && role != .address))
    (fun seen _ => seen)

def inputOf : SSA.Binding → Option SSA.Value
  | .value _ v .. => v
  | .place _ => none

def outputOf (ok : Bool) : SSA.Binding → Option SSA.Value
  | .value _ _ yes no => if ok then yes else no
  | .place _ => none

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
