-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Execution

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
  return Locals.copyAt numeric data pos width

abbrev localStep (vars : Vars) (base : Bases) (s : Slots) (m : Memory) (b : Locals.Block) :=
  b.eval vars s [] base m

def eval (vars : Vars) (base : Bases) (s : Slots) (m : Memory) : Group.Statement → Option Status
  | .atom block => block.eval vars s m base
  | .local_ block => (localStep vars base s m block).map .running
  | _ => none

abbrev step := Bulk.coldStep
abbrev execute := Bulk.cold

theorem successor (w : Code) (base : Bases) (n : Nat) (f : Frame) :
    execute w base (n+1) f =
      match step w base f with
      | .running g => execute w base n g
      | out => out := by
  rfl

theorem block {label : String} {w : Code} (seen : Group.lookup w label = some b)
    (go : eval w.worker.vars base slots m b = some out) :
    step w base ⟨label,slots,m⟩ = out := by
  simp only [step,Bulk.coldStep,Group.step,seen]
  cases b with
  | atom b =>
    change b.eval _ _ _ _ = some out at go
    simp only [Group.perform,id_eq,go,Option.getD_some]
    cases out <;> rfl
  | local_ b =>
    obtain ⟨s,ran,rfl⟩ := Option.map_eq_some'.mp go
    change b.eval _ _ [] _ _ = some s at ran
    simp [Group.perform,ran,Group.Next.visible]
  | call | product | fault => contradiction

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) : Status :=
  match Machine.parse u name with
  | none => .undefined
  | some w => execute w base fuel (Machine.initial w s heap)

end Vive.C.Objects.Incoming
