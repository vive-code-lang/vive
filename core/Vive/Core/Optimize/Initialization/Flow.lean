-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Reference.Visibility.Operands

/-! One control-flow edge for a word of fresh owned storage. A store
    establishes its value, and a load observes it. At an opaque use
    every offset has to have a value. -/
namespace Vive.Core.Initialization.Flow
open Reference
abbrev Lookup := String → Option CheckedProc

structure Caller where
  name : String
  args : List Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Site where
  name : String
  pc : Nat
  owner : Nat
  stack : List Caller := []
  deriving DecidableEq, Repr, Inhabited, Hashable

def Site.goto (p : Site) (pc : Nat) := {p with pc}
def Site.visible (p : Site) (i : Nat) := i != p.owner

inductive Action where
  | pass (next : List Site)
  | read (index : Nat) (next : Site)
  | write (index : Nat) (next : Site)
  deriving Repr, Inhabited

def resume (s : Site) (ok : Bool) : Option Site := do
  let c :: rest := s.stack | none
  let actual ← c.args[s.owner]?
  return ⟨c.name,if ok then c.yes else c.no,actual,rest⟩

def child (lookup : Lookup) (point : Site) (name : String) (args : List Nat) (yes no : Nat) : Option Site := do
  guard (args.count point.owner == 1)
  guard (point.name != name && !point.stack.any (·.name == name))
  let formal := args.idxOf point.owner
  let f ← lookup name
  guard (f.decl.nativeLeaf.isNone && (f.decl.args[formal]?).any fun a => a.live && a.ty == .owner)
  return ⟨name,0,formal,⟨point.name,args,yes,no⟩ :: point.stack⟩

def operation (lookup : Lookup) (words : Nat) (p : Site) (op : Op) (y n : Nat) : Option Action :=
  let next := p.goto
  let plain := fun _ =>
    if Visibility.exposed p.visible op then some (.pass ((Instr.successors (.step op y n)).map next)) else none
  match op with
  | .drop i => if i == p.owner then some (.pass []) else plain ()
  | .move src dst => if src == p.owner then some (.pass [{p with pc := y,owner := dst}]) else plain ()
  | .len dst src =>
    if src != p.owner then plain () else some (.pass (if dst == src then [] else [next y]))
  | .load _ src (.lit i) =>
    if src != p.owner then plain () else
    if words ≤ i.toNat then some (.pass [next n]) else some (.read i.toNat (next y))
  | .store dst (.lit i) _ =>
    if dst != p.owner then plain () else
    if words ≤ i.toNat then some (.pass [next n]) else some (.write i.toNat (next y))
  | .store dst _ _ => if dst == p.owner then some (.pass [next y,next n]) else plain ()
  | .call name _ args ws =>
    if args.contains p.owner then
      (child lookup p name args y n).map fun dest => .pass (if ws.isEmpty then [dest] else [dest,next n])
    else plain ()
  | _ => plain ()

def action (lookup : Lookup) (words : Nat) (p : Site) : Option Action := do
  let q ← lookup p.name
  match ← q.code[p.pc]? with
  | .jump pc => return .pass [p.goto pc]
  | .ret ok => return .pass [← resume p ok]
  | .fault => none
  | .step op y n => operation lookup words p op y n

end Vive.Core.Initialization.Flow
