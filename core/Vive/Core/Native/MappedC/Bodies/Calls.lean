-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context
import Vive.C.Mapped.Worker.Retention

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

/-- A call names a logical signature, a physical parameter list and
the parameters whose value survives every response. -/
structure Receiver where
  proc : CheckedProc
  params : Vive.C.Mapped.Body.Vars
  fixed : Nat → Bool
  returns : Bool → Bool

def Context.returns (w : Context) (flag : Bool) :=
  w.proc.code.any fun ins => match ins with | .ret ok => ok == flag | _ => false

instance : Coe Context Receiver :=
  ⟨fun w => ⟨w.proc,w.worker.params,Vive.C.Mapped.Body.constant w.worker,w.returns⟩⟩

def passes (source : Context) (dest : Receiver) (r : Row) (xs : List Nat) (call : Invocation) :=
  call.params dest.params ∧ call.args.map Actual.slot = xs ∧ xs.length = dest.proc.decl.args.length ∧
  (xs.map source.sort = dest.proc.decl.args.map (logical ∘ (·.ty)) ∧
    xs.map (Vive.C.Mapped.Body.Vars.type? source.worker.vars) = dest.params.map (some ∘ (·.ty))) ∧
  (∀ arg ∈ call.args, arg.pointer = true ∨ ∃ fact ∈ r, fact.1 = arg.slot) ∧
  (∀ fact ∈ inputs dest.proc, supplies r xs call fact)

instance : Decidable (passes s d r xs call) := by unfold passes; infer_instance

def route (dest : Receiver) (call : Invocation) (i j : Nat) :=
  call.referent i = some j ∨ (call.referent i = none ∧ dest.fixed j ∧
    (call.args[j]?).map Actual.slot = some i)

instance : Decidable (route d c i j) := by unfold route; infer_instance

def receives (caller : Context) (callee : Receiver) (r : Row) (xs : List Nat) (call : Invocation)
    (returned : Row) (f : Fact) : Prop :=
  (f.1 ∉ xs ∧ call.referent f.1 = none ∧ f ∈ r) ∨
  (f.1 ∈ xs ∧ f.1 < caller.proc.decl.slots.length ∧ ∀ j ∈ List.range xs.length,
    xs[j]? = some f.1 → (j,f.2) ∈ returned ∧ route callee call f.1 j)

instance : Decidable (receives s d r xs call ret f) := by unfold receives; infer_instance

def restores (src : Context) (dest : Receiver) (r : Row) (xs : List Nat) (call : Invocation) (b : Bool) (pc : Nat) :=
  (if b then call.yes else call.no) = C.label pc ∧ src.active pc ∧
  ∀ fact ∈ src.row pc, receives src dest r xs call (results dest.proc b) fact

instance : Decidable (restores s d r xs call b pc) := by unfold restores; infer_instance

def binds (src : Context) (dest : Receiver) (r : Row) (xs : List Nat) (call : Invocation) (yes no : Nat) :=
  passes src dest r xs call ∧
    ∀ flag, restores src dest r xs call flag (if flag then yes else no) ∨ ¬dest.returns flag

instance : Decidable (binds s d r xs call yes no) := by unfold binds; infer_instance

end Vive.Core.Native.MappedC.Bodies
