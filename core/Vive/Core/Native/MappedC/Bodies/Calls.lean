-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! Check both directions of parameter transfer between mapped workers.
On each exit a demanded caller cell comes from its borrowed formal
or from unchanged, unpassed storage. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Invocation Actual)
abbrev Fact := Nat × Logical

def supplies (r : Row) (xs : List Nat) (call : Invocation) (f : Fact) : Prop :=
  match call.args[f.1]? with
  | none => False
  | some a => xs[f.1]? = some a.slot ∧ (a.slot,f.2) ∈ r

instance : Decidable (supplies r xs call f) := by unfold supplies; split <;> infer_instance

def passes (source dest : Context) (r : Row) (xs : List Nat) (call : Invocation) :=
  call.form dest.worker ∧ call.args.map Actual.slot = xs ∧ xs.length = dest.proc.decl.args.length ∧
  xs.map source.sort = dest.proc.decl.args.map (logical ∘ (·.ty)) ∧
  (∀ arg ∈ call.args, arg.pointer = true ∨ ∃ fact ∈ r, fact.1 = arg.slot) ∧
  (∀ fact ∈ inputs dest.proc, supplies r xs call fact)

instance : Decidable (passes s d r xs call) := by unfold passes; infer_instance

def receives (caller : Context) (r : Row) (xs : List Nat) (call : Invocation)
    (returned : Row) (f : Fact) : Prop :=
  match call.referent f.1 with
  | none => f.1 ∉ xs ∧ f ∈ r
  | some j => f.1 < caller.proc.decl.slots.length ∧ xs.count f.1 = 1 ∧ xs[j]? = some f.1 ∧ (j,f.2) ∈ returned

instance : Decidable (receives s r xs call ret f) := by unfold receives; split <;> infer_instance

def restores (src dest : Context) (r : Row) (xs : List Nat) (call : Invocation) (b : Bool) (pc : Nat) :=
  (if b then call.yes else call.no) = C.label pc ∧ pc < src.proc.code.size ∧
  ∀ fact ∈ src.row pc, receives src r xs call (results dest.proc b) fact

instance : Decidable (restores s d r xs call b pc) := by unfold restores; infer_instance

def binds (src dest : Context) (r : Row) (xs : List Nat) (call : Invocation) (yes no : Nat) :=
  passes src dest r xs call ∧ restores src dest r xs call true yes ∧ restores src dest r xs call false no

instance : Decidable (binds s d r xs call yes no) := by unfold binds; infer_instance

end Vive.Core.Native.MappedC.Bodies
