-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.MethodBindings
import Vive.Core.IR.ProcInstance

namespace Vive.Core

/-- Exact overrides already name a concrete body. Receiver and family
    implementations can forward type arguments to a different generic. -/
inductive MethodChoice where
  | exact (target : String)
  | forward (target : ProcInstance)
  | original
  | missing

abbrev ReceiverLookup := ProcedureBindings → List Ty → Option String

/-- The receiver lookup decides when a policy is fixed. An open caller
    can defer a receiver that might lose to an exact override. -/
@[inline] def ProcedureBindings.choose (b : ProcedureBindings) (types : List Ty)
    (receiver? : ReceiverLookup)
    (exact? := b.targets.lookup types) : MethodChoice :=
  if let some target := exact? then .exact target
  else if let some target := receiver? b types then .forward ⟨target,types.tail⟩
  else if b.hasDefault then .original
  else if let some (target,args) := b.familyTarget? types then .forward ⟨target,args⟩
  else .missing

def ProcInstance.unbound (inst : ProcInstance) : String :=
  s!"no implementation for '{inst.spelling}'"

@[inline,simp] def MethodChoice.resolve (inst : ProcInstance) : MethodChoice → Result ProcInstance
  | .exact n => .ok ⟨n,[]⟩
  | .forward target => .ok target
  | .original => .ok inst
  | .missing => .error inst.unbound

/-- A receiver or family forwards to an ordinary worker, whose own exact tuple
    takes precedence over its default body. -/
@[inline,simp] def MethodChoice.enter (choice : MethodChoice)
    (target? : String → List Ty → Option String) : MethodChoice :=
  match choice with
  | .forward worker => (target? worker.name worker.types).elim choice .exact
  | _ => choice

/-- An unregistered procedure keeps its own body. -/
@[inline,simp] def MethodTable.step (methods : MethodTable) (inst : ProcInstance)
    (receiver? : ReceiverLookup) : MethodChoice :=
  match methods.lookup inst.name with
  | none => .original
  | some row => row.choose inst.types receiver?

/-- Read the bindings for a name, select an implementation or query one exact tuple. -/
structure MethodLookup where
  lookup : String → Option ProcedureBindings
  step : ProcInstance → ReceiverLookup → MethodChoice
  target? : String → List Ty → Option String

@[inline,simp] def MethodLookup.choice (methods : MethodLookup) (inst : ProcInstance)
    (receiver? : ReceiverLookup) : MethodChoice :=
  (methods.step inst receiver?).enter methods.target?

abbrev MethodTable.direct (methods : MethodTable) : MethodLookup :=
  ⟨fun n => methods.lookup n, methods.step, methods.target?⟩

instance : Coe MethodTable MethodLookup := ⟨MethodTable.direct⟩

abbrev MethodTable.choice (methods : MethodTable) := methods.direct.choice

def MethodTable.select (methods : MethodTable) (inst : ProcInstance) : Result ProcInstance :=
  (methods.choice inst ProcedureBindings.receiverTarget?).resolve inst

end Vive.Core
