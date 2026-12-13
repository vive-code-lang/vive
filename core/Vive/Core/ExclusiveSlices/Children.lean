-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Requirements.Uses

/-! Exclusive child parameters before and after worker lowering. -/
namespace Vive.Core.ExclusiveSlices

def element? : Ty → Option Ty
  | .named "mutslice" [t] => some t
  | _ => none

def children (d : Proc) := d.args.takeWhile fun s => (element? s.ty).isSome

/-- A worker's children share the element type of its backing buffer.
    A method's windows address private copies. Look up the original
    start formals, which keep the names of the parameters they replaced. -/
def namedChildren (worker : Proc) : List Slot :=
  worker.childWindows.zipIdx.filterMap fun (_,i) => do
    let .buf elem := (← worker.args.head?).ty | none
    let name ← worker.sourceSlots.lookup (← worker.args[1+2*i]?).name
    return {name,ty := .named "mutslice" [elem],live := true}

/-- Exclusive children share slot zero. Private coordinates follow it, then
    the ordinary inputs and results in their original order. -/
structure Prefix where
  children : Nat
  physical : Nat

def Prefix.forWorker (source : Proc) (arity : Nat) : Prefix :=
  let n := (ExclusiveSlices.children source).length
  ⟨n,arity - (source.args.length - n)⟩

private def Prefix.ordinary (p : Prefix) (i : Nat) := i - p.physical + p.children

def Prefix.positions (p : Prefix) (xs : List Nat) :=
  (if xs.contains 0 then List.range p.children else []) ++
  ((xs.filter (· ≥ p.physical)).map p.ordinary)

def Prefix.identity (p : Prefix) : Effects.Identity → Effects.Identity
  | .input i path => if i < p.physical then .unknown else .input (p.ordinary i) path
  | v => v

def framePolicy (frame? : Option Prefix) (policy : Effects.Policy) : Effects.Policy :=
  match frame?,policy with
  | some frame,.allows limits =>
    .allows (limits.flatMap fun p => (frame.positions [p.slot]).map fun i => {p with slot := i})
  | _,_ => policy

/-- A shared byte descriptor occupies an ordinary slot after the children. -/
def frameUse (lookup : String → Option Prefix) (u : Requirements.Use) : Requirements.Use :=
  match u.goal with
  | .restricted app p => {u with goal := .restricted app (framePolicy (lookup app.name) p)}
  | .sharedBank app i => {u with goal := .sharedBank app ((lookup app.name).elim i (·.ordinary i))}
  | _ => u

end Vive.Core.ExclusiveSlices
