-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Route
import Vive.Core.Native.ViewC.Group.Available
import Vive.Core.Native.ViewC.Rules

/-! Check the available operands and the fallback body of a
    contiguous byte fill. The selected branch captures the initial
    view and value, both invariant across the fallback backedges. -/
namespace Vive.Core.Native.ViewC.Group
open C.Scalar (Expr)
open C.Views (Vars)
open C.Views.Paint (Plan Route)
variable {p : Checked}

def steady (vars : Vars) (i : Nat) : Arg → Expr → Prop
  | .lit k,e => e = C.Views.Counted.constant k
  | .reg j,.load (.outer pos) => C.Views.word? vars pos = some j ∧ j ≠ i
  | _,_ => False
instance : Decidable (steady vars i arg e) := by unfold steady; split <;> infer_instance

private def operand? (vars : Vars) : Expr → Option Arg
  | .literal .u64 n => some (.lit n.toNat.toUInt64)
  | .load (.outer pos) => (C.Views.word? vars pos).map (fun j => .reg j)
  | _ => none

def wordSupplied (f : Member p texts) (i : Nat) :=
  (f.proc.decl.args[i]?).any (fun a => a.live && a.ty == .word)

inductive Captured (f : Member p texts) : Arg → Prop where
  | literal : Captured f (.lit n)
  | kept (given : wordSupplied f j) (held : Transfers.Retention p [(f.key.1,j)]) : Captured f (.reg j)

private def capture? (f : Member p texts) (v : Arg) : Option (PLift (Captured f v)) :=
  match v with
  | .lit _ => some ⟨.literal⟩
  | .reg j => do
    if given : wordSupplied f j then
      let held ← (Transfers.Retention.inspect p [(f.key.1,j)]).toOption
      return ⟨.kept given held⟩
    none

def fillOperands (vars : Vars) (t : Plan) (i k : Nat) (bound color : Arg) :=
  C.Views.word? vars t.index = some i ∧ C.Views.view? vars t.view true = some k ∧
  C.Views.view? vars t.view = some k ∧ i ≠ k ∧ steady vars i bound t.limit ∧ steady vars i color t.color ∧
  0 < t.minimum ∧ vars.all (fun v => v.name != "laps" && v.name != "bytes")
instance : Decidable (fillOperands vars t i k n b) := by unfold fillOperands; infer_instance

structure PaintCheck (f : Member p texts) (t : Plan) (i : Nat) (bound : Arg) where
  route : Route
  path : route.shape t f.worker
  k : Nat
  color : Arg
  operands : fillOperands f.worker.vars t i k bound color
  ready : Captured f color
  view : Available f t.view

def paintCheck? (f : Member p texts) (t : Plan) (i : Nat) (bound : Arg) : Option (PaintCheck f t i bound) := do
  let ⟨r,path⟩ ← C.Views.Paint.route? t f.worker
  let k ← C.Views.view? f.worker.vars t.view
  let v ← operand? f.worker.vars t.color
  if ok : fillOperands f.worker.vars t i k bound v then
    let ready ← capture? f v
    let h ← available? f t.view
    return ⟨r,path,k,v,ok,ready.down,h.down⟩
  none

end Vive.Core.Native.ViewC.Group
