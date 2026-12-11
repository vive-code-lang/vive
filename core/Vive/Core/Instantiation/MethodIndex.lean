-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Analysis.Associations
import Vive.Core.DeferredIndex

namespace Vive.Core

/-- Open and concrete calls use the same bindings and exact tuple index. -/
structure MethodLookup where
  lookup : String → Option ProcedureBindings
  choice : ProcInstance → ReceiverLookup → MethodChoice
  target? : String → List Ty → Option String

abbrev MethodTable.direct (methods : MethodTable) : MethodLookup :=
  ⟨fun n => methods.lookup n, methods.choice, methods.target?⟩

/-- A saved index belongs to the ordered bindings from which it was built. -/
abbrev MethodIndex (methods : MethodTable) := {lookup : MethodLookup // lookup = methods.direct}

private abbrev Targets := Analysis.Associations (List Ty) String

private def targets (b : ProcedureBindings) : Targets :=
  if b.targets.tail.isEmpty then ⟨fun ts => b.targets.lookup ts⟩
  else Analysis.Associations.ofList b.targets

/-- Construct a tuple index only for methods the caller actually uses. -/
private def entry (b : ProcedureBindings) :=
  (b,Thunk.mk fun _ => targets b)

@[noinline] private def prepared (methods : MethodTable) (width : Nat) : MethodLookup :=
  if width ≤ 32 || methods.isEmpty then methods.direct else
  let rows := deferredIndex fun _ => Analysis.Associations.ofList (methods.map fun (n,b) => (n,entry b))
  { lookup := fun n => (rows.get.lookup n).map Prod.fst
    target? := fun n types => (rows.get.lookup n).bind fun (_,ts) => ts.get.lookup types
    choice := fun i receiver? =>
      match rows.get.lookup i.name with
      | none => .original
      | some (b,ts) => b.choose i.types receiver? (ts.get.lookup i.types) }

private theorem lookup_entry (methods : MethodTable) (n : String) :
    (methods.map fun (k,b) => (k,entry b)).lookup n = (methods.lookup n).map entry := by
  induction methods with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨k,v⟩ := b
    simp only [List.map_cons,List.lookup_cons]
    cases n == k <;> first | exact ih | rfl

private theorem prepared_eq (methods : MethodTable) (width : Nat) :
    methods.direct = prepared methods width := by
  unfold prepared
  split
  · rfl
  have read (b : ProcedureBindings) : targets b = Analysis.Associations.ofList b.targets := by
    unfold targets; split <;> rfl
  simp only [MethodTable.direct,deferredIndex,Thunk.get,Analysis.Associations.ofList,lookup_entry]
  congr 1
  · funext n
    cases methods.lookup n <;> rfl
  · funext i recv
    unfold MethodTable.choice
    cases methods.lookup i.name
    · rfl
    · simp only [Option.map,entry,Thunk.get,read]
  · funext n types
    unfold MethodTable.target?
    cases methods.lookup n
    · rfl
    · simp only [Option.map,entry,Thunk.get,read]
      rfl

/-- The batch size estimates whether repeated lookup will repay the cost
    of indexing. It has no effect on the selected implementation. -/
def MethodTable.index (methods : MethodTable) (width : Nat) : MethodIndex methods :=
  ⟨prepared methods width, (prepared_eq methods width).symm⟩

abbrev MethodIndex.read {methods : MethodTable} (_ : MethodIndex methods) := methods.direct

@[inline] private def saved {methods : MethodTable} (index : MethodIndex methods) := index.val

@[csimp] private theorem saved_eq : @MethodIndex.read = @saved :=
  funext fun _ => funext fun index => index.property.symm

end Vive.Core
