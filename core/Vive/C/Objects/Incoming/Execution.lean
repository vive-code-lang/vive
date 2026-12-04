-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Bindings

namespace Vive.C.Objects.Incoming
open Machine (Vars Slots Bases Code Frame Status Datum)
open Scalar (Expr)

/-- A slice parameter denotes an interval in the caller's allocation
    table. The null descriptor produced by an empty subrange also
    supplies length zero to a subsequent indexed access. -/
def view (s : Slots) (i : Nat) : Option View := do
  match ← s[i]?.join with
  | .descriptor v => return v
  | .emptySlice => return ⟨0,0,0⟩
  | _ => none

def window (v : View) (i n : UInt64) (width : Nat) : Option Datum :=
  if i > v.length || n > v.length-i then none
  else if n.toNat = 0 then some .emptySlice
  else some (.descriptor ⟨v.region,v.position i width,n⟩)

def item (v : View) (i : UInt64) (width : Nat) : View := ⟨v.region,v.position i width,1⟩

/-- Dereference the element pointer in the current heap, applying
    the byte displacement of the actual selected member. -/
def load (m : Memory) (v : View) (off width : Nat) (numeric : Option Storage) : Option Datum := do
  let data ← m[v.region]?
  let pos := v.start.toNat+off
  guard (pos+width ≤ data.size)
  return Locals.copy numeric ⟨v.region,pos,data,0,1⟩ width

def localStep (vars : Vars) (base : Bases) (s : Slots) (m : Memory) : Locals.Block → Option Frame
  | .sequence (.window dst e start len y n) => do
    guard e.count.isNone
    let v ← view s e.source.slot
    let env := Machine.env vars s base
    match window v (← env.word start) (← env.word len) e.width with
    | none => return ⟨n,s,m⟩
    | some d => Locals.write s m dst d y
  | .sequence (.item dst e idx y n) => do
    guard e.count.isNone
    let v ← view s e.source.slot
    let i ← (Machine.env vars s base).word idx
    if i < v.length then Locals.write s m dst (.descriptor (item v i e.width)) y
    else return ⟨n,s,m⟩
  | .copy dst src width numeric y => do
    guard src.indirect
    let v ← view s src.slot
    Locals.write s m dst (← load m v src.offset width numeric) y
  | _ => none

def eval (vars : Vars) (base : Bases) (s : Slots) (m : Memory) : Group.Statement → Option Status
  | .atom block => block.eval vars s m base
  | .local_ block => (localStep vars base s m block).map .running
  | _ => none

def step (code : Code) (base : Bases) (f : Frame) :=
  ((Group.lookup code f.label).bind (eval code.worker.vars base f.slots f.heap)).getD .undefined

def execute (code : Code) (base : Bases) : Nat → Frame → Status
  | 0,f => .running f
  | n+1,f => match step code base f with
    | .running f => execute code base n f
    | out => out

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) : Status :=
  match Machine.parse u name with
  | none => .undefined
  | some w => execute w base fuel (Machine.initial w s heap)

end Vive.C.Objects.Incoming
