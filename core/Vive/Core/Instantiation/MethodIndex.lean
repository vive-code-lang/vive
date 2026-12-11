-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Analysis.Associations
import Vive.Core.DeferredIndex

namespace Vive.Core

/-- Open and concrete calls use the same bindings and exact tuple index. -/
structure MethodIndex where
  lookup : String → Option ProcedureBindings
  choice : ProcInstance → ReceiverLookup → MethodChoice

abbrev MethodTable.direct (methods : MethodTable) : MethodIndex :=
  ⟨fun n => methods.lookup n, methods.choice⟩

/-- The batch size estimates whether repeated lookup will repay the cost
    of indexing. It has no effect on the selected implementation. -/
abbrev MethodTable.index (methods : MethodTable) (_width : Nat) := methods.direct

private abbrev Targets := Analysis.Associations (List Ty) String

private def targets (b : ProcedureBindings) : Targets :=
  if b.targets.tail.isEmpty then ⟨fun ts => b.targets.lookup ts⟩
  else Analysis.Associations.ofList b.targets

/-- Construct a tuple index only for methods the caller actually uses. -/
private def entry (b : ProcedureBindings) :=
  (b,Thunk.mk fun _ => targets b)

@[noinline] private def prepared (methods : MethodTable) (width : Nat) : MethodIndex :=
  if width ≤ 32 || methods.isEmpty then methods.direct else
  let rows := deferredIndex fun _ => Analysis.Associations.ofList (methods.map fun (n,b) => (n,entry b))
  { lookup := fun n => (rows.get.lookup n).map Prod.fst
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

@[csimp] private theorem index_eq : MethodTable.index = prepared := by
  funext methods width
  unfold prepared
  split
  · rfl
  have read (b : ProcedureBindings) : targets b = Analysis.Associations.ofList b.targets := by
    unfold targets; split <;> rfl
  simp only [MethodTable.index,MethodTable.direct,deferredIndex,Thunk.get,Analysis.Associations.ofList,lookup_entry]
  congr 1
  · funext n
    cases methods.lookup n <;> rfl
  · funext i recv
    unfold MethodTable.choice
    cases methods.lookup i.name
    · rfl
    · simp only [Option.map,entry,Thunk.get,read]

end Vive.Core
