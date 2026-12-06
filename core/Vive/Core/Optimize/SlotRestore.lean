-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model

namespace Vive.Core.SlotRestore

/-- Logical location of a store. Packing follows it into an enclosing
    product and unpacking takes it out again. -/
structure Holder where
  slot : Nat
  fields : List Nat := []
  deriving DecidableEq

structure Vacancy where
  table : Holder
  index : Arg
  deriving DecidableEq

def join (a b : Option Vacancy) := if a == b then a else none

def Holder.relocated? (h : Holder) : Op → Option Holder
  | .pack dst fields => do
    let j ← fields.findIdx? (· == h.slot)
    return ⟨dst,j :: h.fields⟩
  | .unpack src fields => do
    guard (src == h.slot)
    let j :: rest := h.fields | none
    let dst ← fields[j]?
    guard (!(fields.drop (j+1)).contains dst)
    return ⟨dst,rest⟩
  | _ => none

def Holder.after? (h : Holder) (op : Op) (ok : Bool) :=
  if CallFrame.keeps {} h.slot ok op then some h else if ok then h.relocated? op else none

def stableIndex (idx : Arg) (op : Op) (ok : Bool) : Bool :=
  match idx with | .lit _ => true | .reg i => CallFrame.keeps {} i ok op

def kept? (op : Op) (ok : Bool) (v : Option Vacancy) : Option Vacancy := do
  let s ← v
  guard (stableIndex s.index op ok)
  let table ← s.table.after? op ok
  return {s with table}

def next (op : Op) (ok : Bool) (v : Option Vacancy) : Option Vacancy :=
  if ok then
    match op with
    | .stake t idx out => if t != out && stableIndex idx op ok then some ⟨⟨t,[]⟩,idx⟩ else none
    | _ => kept? op ok v
  else kept? op ok v

def refuses (op : Op) := CallFrame.canRefuse op || op matches .call ..

def edges (q : CheckedProc) (pc : Nat) (v : Option Vacancy) : List (Nat × Option Vacancy) :=
  match q.code[pc]? with
  | some (.jump dst) => [(dst,v)]
  | some (.step op y n) =>
    let pass := (y,next op true v)
    if refuses op then [pass, (n,next op false v)] else [pass]
  | _ => []

def choose (ins : Instr) (before : Option Vacancy) : Bool :=
  match ins with
  | .step (.sput t idx _) .. => before == some ⟨⟨t,[]⟩,idx⟩
  | _ => false

def solve (p : CheckedProc) := Analysis.forward p.code.size none join (edges p)

/-- A successful take supplies both bounds and vacancy. Follow that fact
    through reads and edits of separate places, intersecting it at joins.
    Any write to the store or key, including via a containing record, kills
    it. Passing the store to an arbitrary worker counts as a write. -/
def sites (p : CheckedProc) : Array Bool :=
  if !p.code.any (· matches .step (.stake ..) ..) then #[] else
    match solve p with
    | none => #[]
    | some before => p.code.mapIdx fun pc ins => choose ins before[pc]?.join.join

end Vive.Core.SlotRestore
