-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Native.ViewC.Group.Routing

/-! A dispatch can inspect the length of a view before the source
    executes its first byte transfer. Follow the live input through
    calls and prove the descriptor still occupies the same slot. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def supplied (f : Member p texts) (i : Nat) :=
  (f.proc.decl.args[i]?).any (fun a => a.live && a.ty.isByteView)

inductive Available (f : Member p texts) (view : C.Scalar.Place) : Prop where
  | input (bound : C.Views.view? f.worker.vars view = some i) (given : supplied f i)
      (kept : Transfers.Retention p [(f.key.1,i)])

def available? (f : Member p texts) (view : C.Scalar.Place) : Option (PLift (Available f view)) :=
  match bound : C.Views.view? f.worker.vars view with
  | none => none
  | some i => do
    if h : supplied f i then
      let keep ← (Transfers.Retention.inspect p [(f.key.1,i)]).toOption
      return ⟨.input bound h keep⟩
    none
abbrev Accessible (f : Member p texts) (limits : List C.Views.Tiling.Limit) :=
  ∀ l ∈ limits, Available f l.view

def accessible? (f : Member p texts) (limits : List C.Views.Tiling.Limit) : Option (PLift (Accessible f limits)) :=
  Certification.all (fun l => available? f l.view) limits

end Vive.Core.Native.ViewC.Group
