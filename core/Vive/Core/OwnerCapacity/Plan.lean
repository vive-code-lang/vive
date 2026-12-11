import Vive.Analysis.FactRules
import Vive.Analysis.Indexed
import Vive.Core.OwnerHeaders.Effects
import Vive.Analysis.Flow.Solver

/-! Track the minimum capacity of live owners across a procedure. -/
namespace Vive.Core.OwnerCapacity

abbrev Facts := List Nat

namespace Transfer

def measured (cap : Nat) : Arg → Bool
  | .reg i => i == cap
  | .lit _ => false

def alloc (cap d : Nat) (amount : Arg) (ok : Bool) (fs : Facts) : Facts :=
  if d == cap then [] else
    let rest := fs.filter (· != d)
    if ok && measured cap amount then d :: rest else rest

def move (cap a b : Nat) (fs : Facts) : Facts :=
  if a == cap || b == cap then [] else
    let rest := fs.filter fun i => i != a && i != b
    if fs.contains a then b :: rest else rest

def unaffected (target : Option CheckedProc) (args : List Nat) (i : Nat) :=
  !args.contains i || target.any fun callee =>
    callee.decl.nativeLeaf.isNone && !callee.code.isEmpty &&
      Analysis.Indexed.all args fun j a => a != i || OwnerHeaders.fixed callee j

def returning (p : Checked) (cap : Nat) (name : String) (args fs : List Nat) : Facts :=
  if fs.isEmpty || args.contains cap then [] else
    let target := p.findProc? name
    if args.all fs.contains && target.any OwnerHeaders.onlyMoves then fs else fs.filter (unaffected target args)

def ordinary (cap : Nat) (ok : Bool) (op : Op) (fs : Facts) : Facts :=
  if fs.isEmpty then [] else
  match Range.writtenSlots ok op, inline (OwnerHeaders.written ok op) with
  | some words,some headers => if words.contains cap then [] else fs.filter fun i => !headers.contains i
  | _,_ => []

end Transfer

open Transfer

def apply (p : Checked) (cap : Nat) (ok : Bool) (fs : Facts) (op : Op) : Facts :=
  match op with
  | .alloc d amount => alloc cap d amount ok fs
  | .move a b => move cap a b fs
  | .len d src => if d == cap && src != cap then [src] else ordinary cap ok op fs
  | .call name _ args [] => returning p cap name args fs
  | .call _ _ _ (_ :: _) => []
  | _ => ordinary cap ok op fs

def edges (p : Checked) (proc : CheckedProc) (cap pc : Nat) (fs : Facts) : List (Nat × Facts) :=
  (proc.code[pc]?).elim [] fun ins =>
    match ins with
    | .step (.call name _ args []) .. =>
      -- A plain call preserves the same owner capacities on both exits.
      let out := returning p cap name args fs
      ins.mapEdges fs fun _ _ => out
    | _ => ins.mapEdges fs fun ok op => apply p cap ok fs op

def solve (p : Checked) (proc : CheckedProc) (cap : Nat) :=
  Analysis.forward proc.code.size [] Analysis.FactRules.join (edges p proc cap)

structure Certificate (p : Checked) (proc : CheckedProc) (cap : Nat) where
  table : Array (Option Facts)
  closed : solve p proc cap = some table

def Certificate.admits (c : Certificate p proc cap) (pc i : Nat) :=
  (c.table[pc]?).join.any fun fs => fs.contains i

end Vive.Core.OwnerCapacity
