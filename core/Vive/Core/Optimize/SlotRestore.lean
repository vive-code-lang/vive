-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model

namespace Vive.Core.SlotRestore

/-- Logical location of a store. Packing follows it into an enclosing
    product and unpacking takes it out again. -/
structure Holder where
  slot : Nat
  fields : List Nat := []
  deriving DecidableEq

/-- The original element and its first-level projections all start in
    the take's output. Position zero represents the whole slot. -/
def Holder.part (slot : Nat) : Nat → Holder
  | 0 => ⟨slot,[]⟩
  | j+1 => ⟨slot,[j]⟩

structure Vacancy where
  table : Holder
  index : Arg
  origins : Array (Option Holder)
  deriving DecidableEq

def Vacancy.captured (table : Nat) (idx : Arg) (out fields : Nat) : Vacancy :=
  ⟨⟨table,[]⟩, idx, Array.ofFn (n := fields+1) fun j => some (Holder.part out j)⟩

def Vacancy.resident (v : Vacancy) (out j : Nat) :=
  v.origins[j]?.join == some (Holder.part out j)

def shared (a b : Option Holder) := if a == b then a else none

def join (a b : Option Vacancy) : Option Vacancy := do
  let x ← a
  let y ← b
  guard (x.table == y.table && x.index == y.index)
  return {x with origins := x.origins.zipWith shared y.origins}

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

/-- Returning an octet loan leaves the descriptor in its original
    place. Edits went straight to its separately allocated bytes. -/
def Holder.payload? (h : Holder) (op : Op) (ok : Bool) :=
  match op with
  | .returnOctets _ src _ => if h == Holder.mk src [] then some h else h.after? op ok
  | _ => h.after? op ok

def stableIndex (idx : Arg) (op : Op) (ok : Bool) : Bool :=
  match idx with | .lit _ => true | .reg i => CallFrame.keeps {} i ok op

def kept? (op : Op) (ok : Bool) (v : Option Vacancy) : Option Vacancy := do
  let s ← v
  guard (stableIndex s.index op ok)
  let table ← s.table.after? op ok
  return {s with table, origins := s.origins.map fun f => f.bind (·.payload? op ok)}

def next (width : Nat → Nat) (op : Op) (ok : Bool) (v : Option Vacancy) : Option Vacancy :=
  if ok then
    match op with
    | .stake t idx out => if t != out && stableIndex idx op ok then some (Vacancy.captured t idx out (width out)) else none
    | _ => kept? op ok v
  else kept? op ok v

def refuses (op : Op) := CallFrame.canRefuse op || op matches .call ..

def edges (q : CheckedProc) (width : Nat → Nat) (pc : Nat) (v : Option Vacancy) : List (Nat × Option Vacancy) :=
  match q.code[pc]? with
  | some (.jump dst) => [(dst,v)]
  | some (.step op y n) =>
    let pass := (y,next width op true v)
    if refuses op then [pass, (n,next width op false v)] else [pass]
  | _ => []

def choose (ins : Instr) (before : Option Vacancy) : Option Vacancy :=
  match ins with
  | .step (.sput t idx _) .. => before.filter fun v => v.table == Holder.mk t [] && v.index == idx
  | _ => none

def solve (p : CheckedProc) (width : Nat → Nat) :=
  Analysis.forward p.code.size none join (edges p width)

/-- A successful take supplies both bounds and vacancy. Follow that fact
    through reads and edits of separate places, intersecting it at joins.
    Any write to the store or key, including via a containing record, kills
    it. Passing the store to an arbitrary worker counts as a write. -/
def sites (p : CheckedProc) (width : Nat → Nat) : Array (Option Vacancy) :=
  if !p.code.any (· matches .step (.stake ..) ..) then #[] else
    match solve p width with
    | none => #[]
    | some before => p.code.mapIdx fun pc ins => choose ins before[pc]?.join.join

/-- Share the widths across workers. Only a taken product needs its field count. -/
abbrev FieldCounts := Thunk (Std.HashMap String Nat)

def fieldCounts (records : List Record) : FieldCounts := Thunk.mk fun _ =>
  records.foldl (fun counts r =>
    if r.isHostOwned || !r.cases.isEmpty then counts else counts.insert r.name r.fields.length) {}

def plan (p : CheckedProc) (counts : FieldCounts) : Thunk (Array (Option Vacancy)) :=
  Thunk.mk fun _ =>
    let slots := Thunk.mk fun _ => p.decl.slots.toArray
    sites p fun i => match slots.get[i]!.ty with
      | .named name _ => counts.get.getD name 0
      | _ => 0

end Vive.Core.SlotRestore
