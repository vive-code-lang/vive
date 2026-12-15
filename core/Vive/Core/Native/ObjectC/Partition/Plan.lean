-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WrittenSlots
import Vive.Core.Native.ObjectC.Machine.Change
import Vive.Core.Native.ObjectC.Locals.Path
import Vive.Analysis.Reachable

namespace Vive.Core.Native.ObjectC.Partition
open Reference.ObjectCodec (aligned parts composite)
open Machine (Scope)
open Vive.Analysis.Reachable (reachableFromRoots)

structure Layout where
  owner : Nat
  shape : ObjectShape
  slots : List Nat
  deriving DecidableEq, Repr

/-- The logical slots designate distinct members whose bytes all
    reside inside one actual local or pointed-to parameter. -/
def valid (ctx : Scope) (p : Layout) :=
  ctx.kind p.owner = .object p.shape ∧ composite p.shape ∧ aligned p.shape ∧
  (parts p.shape).length = p.slots.length ∧ p.slots.Nodup ∧
  (∀ i ∈ p.slots, ctx.vars.length ≤ i ∧ i < ctx.kinds.size) ∧
  ∀ pair ∈ (parts p.shape).zip p.slots, ctx.kinds[pair.2]? = some (Locals.target pair.1.1)
instance : Decidable (valid ctx p) := by unfold valid; infer_instance

abbrev Plan := List (Nat × Layout)

def phase (plan : Plan) (pc : Nat) := if pc = 0 then none else plan.lookup pc

private def edges (q : CheckedProc) (owner pc : Nat) : Result (List Nat) :=
  .ok (match q.code[pc]? with
    | some (.jump next) => [next]
    | some (.step (.pack dst _) y n) => if dst == owner then [] else [y,n]
    | some (.step _ y n) => [y,n]
    | _ => [])

/-- Propose the open partition at labels reached from an unpack
    before repacking. The block checker validates every transition. -/
def discover (q : CheckedProc) (ctx : Scope) : Plan := Id.run do
  if ctx.vars.length = ctx.kinds.size then return []
  let mut result := []
  for ins in q.code do
    let .step (.unpack src xs) next _ := ins | continue
    let .object shape := ctx.kind src | continue
    let p := Layout.mk src shape xs
    if !decide (valid ctx p) then continue
    let .ok labels := reachableFromRoots [next] (edges q src) | continue
    result := result ++ labels.map (·,p)
  return result

def suffix (ctx : Scope) := List.range' ctx.vars.length (ctx.kinds.size-ctx.vars.length)

theorem inSuffix {ctx : Scope} : i ∈ suffix ctx ↔ ctx.vars.length ≤ i ∧ i < ctx.kinds.size := by
  rw [suffix,List.mem_range'_1]
  omega

abbrev stable (p : Layout) (op : Core.Op) :=
  Range.preservesSlot p.owner op = true ∧ Machine.writesSlot op ≠ some p.owner

def allowed (part : Option Layout) (op : Core.Op) :=
  match part with
  | none => True
  | some p => stable p op
instance : Decidable (allowed part op) := by unfold allowed; split <;> infer_instance

/-- A divmod can write a word that no C instruction can address.
    Every active member must still keep its exact value. -/
abbrev keeps (ctx : Scope) (row : Option Layout) (i : Nat) (op : Core.Op) :=
  Range.preservesSlot i op = true ∨ ((op matches .borrow ..) ∧ Machine.writesSlot op ≠ some i) ∨
    ((op matches .divmod ..) ∧ ctx.discarded i ∧ i ∉ row.elim [] Layout.slots)

def retains (ctx : Scope) (plan : Plan) (pc : Nat) : Instr → Prop
  | .jump target => phase plan target = phase plan pc
  | .step op y n => (∀ i ∈ suffix ctx, keeps ctx (phase plan pc) i op) ∧ allowed (phase plan pc) op ∧ ∀ flag : Bool, phase plan (if flag then y else n) = phase plan pc
  | .ret _ => phase plan pc = none
  | .fault => True
instance : Decidable (retains ctx plan pc ins) := by unfold retains; split <;> infer_instance

def outside (plan : Plan) (pc y n : Nat) := phase plan pc = none ∧ ∀ ok : Bool, phase plan (if ok then y else n) = none
instance : Decidable (outside plan pc y n) := by unfold outside; infer_instance

end Vive.Core.Native.ObjectC.Partition
