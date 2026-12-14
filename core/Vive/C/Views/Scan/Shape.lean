-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks
import Vive.C.Scalar.Scope.References

/-! Check the slots and terminal paths of a projected comparison.
    Its three transient word locations lie in automatic storage.
    All three return paths can read only the parameter prefix,
    so the transient words are dead there. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

structure Registers where
  index : Nat
  a : Nat
  b : Nat
  first : Nat
  second : Nat
  limit : Place
  stop : Nat

def Registers.scratch (r : Registers) := [r.index,r.a,r.b]

def Registers.slots (r : Registers) (w : Worker) (t : Plan) (c : Path) :=
  word? w.vars t.region.index = some r.index ∧ word? w.vars c.left = some r.a ∧ word? w.vars c.right = some r.b ∧
  view? w.vars t.region.left = some r.first ∧ view? w.vars t.region.right = some r.second ∧
  t.limit = operand r.limit ∧ word? w.vars r.limit = some r.stop
instance : Decidable (Registers.slots r w t c) := by unfold Registers.slots; infer_instance

def Registers.separate (r : Registers) (w : Worker) :=
  r.a ≠ r.b ∧ r.a ≠ r.index ∧ r.b ≠ r.index ∧
  ∀ n ∈ r.scratch, w.params.length ≤ n ∧ n ≠ r.first ∧ n ≠ r.second ∧ n ≠ r.stop
instance : Decidable (Registers.separate r w) := by unfold Registers.separate; infer_instance

def Registers.from? (w : Worker) (t : Plan) (c : Path) : Option Registers := do
  let .load (.outer limit) := t.limit | none
  return ⟨← word? w.vars t.region.index,← word? w.vars c.left,← word? w.vars c.right,
    ← view? w.vars t.region.left,← view? w.vars t.region.right,limit,← word? w.vars limit⟩

def Path.rows (s : Path) (w : Worker) (p : Plan) :=
  w.fetch p.direct = some p.plain.block ∧ ∀ k ∈ p.points, w.fetch (s.label p k) = some (s.row p k).block
instance : Decidable (Path.rows s w p) := by unfold Path.rows; infer_instance

def parameter (w : Worker) : Scalar.Object → Bool
  | .outer (.field p "len") => (view? w.vars p).any (· < w.params.length)
  | .outer p => (number? w.vars p).any (· < w.params.length)
  | .temp _ => false

inductive Tail (w : Worker) : String → Prop
  | ret (found : w.fetch dst = some (.ret ok)) : Tail w dst
  | put (found : w.fetch dst = some (.assign p e next))
      (reads : (Scalar.Scoped.references e).all (parameter w)) (more : Tail w next) : Tail w dst

private def tail? (w : Worker) (dst : String) : Nat → Option (PLift (Tail w dst))
  | 0 => none
  | fuel+1 => match h : w.fetch dst with
    | some (.ret _) => some ⟨.ret h⟩
    | some (.assign _ e next) =>
      if reads : (Scalar.Scoped.references e).all (parameter w) then
        (tail? w next fuel).map fun ok => ⟨.put h reads ok.down⟩
      else none
    | _ => none

structure Shape (w : Worker) (t : Plan) (path : Path) (slots : Registers) : Prop where
  rows : path.rows w t
  vars : slots.slots w t path
  distinct : slots.separate w
  tail : ∀ sign, Tail w (t.edges.choose sign)

structure Inspection (w : Worker) (t : Plan) where
  path : Path
  regs : Registers
  shape : Shape w t path regs

def inspect? (w : Worker) (t : Plan) : Option (Inspection w t) := do
  let path ← t.path?
  let r ← Registers.from? w t path
  guard (w.vars.all (fun v => v.name != "end" && v.name != "cmp"))
  if ok : path.rows w t ∧ r.slots w t path ∧ r.separate w then
    let same ← tail? w t.edges.equal w.blocks.length
    let less ← tail? w t.edges.less w.blocks.length
    let greater ← tail? w t.edges.greater w.blocks.length
    return ⟨path,r,ok.1,ok.2.1,ok.2.2,fun sign => match sign with
      | .lt => less.down | .eq => same.down | .gt => greater.down⟩
  none

end Vive.C.Views.Scan
