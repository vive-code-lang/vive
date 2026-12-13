-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Command
import Vive.Compiler.Load
import Vive.Core.Disposal
import Vive.Core.Run

namespace Vive.Core.TaskObservation
open Reference

/-- Check the actual library declarations and the closing operation's two exits. -/
private def shape (p : Checked) (scope : Vive.Source.FileExports) : Bool := Id.run do
  let named := fun k => Ty.named (scope.nominals.get! k) []
  let openGroup := named "TaskScope"
  let closing := named "ClosingScope"
  let observations := [named "Observation", named "Observations"]
  let some close := (scope.procedures["scope_close"]?).bind p.findProc? | return false
  let [old,new] := close.decl.args | return false
  let some finish := (scope.procedures["scope_finish"]?).bind p.findProc? | return false
  let [rest] := finish.decl.args | return false
  return openGroup.dropParams p.records == none && closing.dropParams p.records == none &&
    observations.all (fun t => t.scopeRoot? p.records == some openGroup && t.dropParams p.records == some []) &&
    old.ty == openGroup && old.live && !close.decl.liveOnExit true old && !close.decl.liveOnExit false old &&
    new.ty == closing && !new.live && !close.decl.liveOnExit true new && close.decl.liveOnExit false new &&
    rest.ty == closing && rest.live && !finish.decl.liveOnExit true rest && finish.decl.liveOnExit false rest

open Lean Elab Command in
run_cmd
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let files ← Vive.Source.load (dir / "client.vive")
  let client ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let origin := (← IO.FS.realPath (dir / "scope.vive")).toString
  let some scope := files.exports[origin]? | throwError "missing scope declarations"
  unless shape client scope do throwError "the linked observation and closing declarations do not match the scope proof"

/-- With a live anchored observation or collection, both the named view and the
    underlying scope remain protected in the actual checker. -/
theorem protects_scope {slots : Array SlotState} {owner root observation : Nat}
    (view : slots[root]? = some (.borrowed owner))
    (held : slots[observation]? = some (.borrowed root)) :
    SlotState.hasLoan slots owner = true ∧ SlotState.hasLoan slots root = true :=
  ⟨(BorrowPath.extend (.direct view) held).protects_root,
    (BorrowPath.direct held).protects_root⟩

/-- The source rule for a live position can admit only its exact view slot. -/
theorem exact_view {held : SlotState} {root other : Nat}
    (a : ScopedRecords.checkSource held root = .ok ())
    (b : ScopedRecords.checkSource held other = .ok ()) : root = other :=
  ScopedRecords.cannot_switch a b

/-- A successful disposal analysis cannot contain an open or closing scope
    at an implicit destruction site if its source type has no disposer. -/
theorem obligation_survives {records : List Record} {sites : List (String × Ty)}
    {loc : String} {ty : Ty} {parameters : List String}
    (mandatory : ty.dropParams records = none)
    (accepted : Disposal.requirements records sites = .ok parameters) : (loc,ty) ∉ sites := by
  intro present
  obtain ⟨_,needed,_⟩ := Disposal.requirements_sound accepted present
  simp [mandatory] at needed

/-- Dropping any other live value leaves the scope slot unchanged, even if
    destruction of the collection changes the reference allocator state. -/
theorem drop_other (policy : RunPolicy) (slots : Slots) (mem : Memory) (e : Effect)
    {owner i : Nat} (distinct : i ≠ owner)
    (ran : runOp policy slots mem (.drop i) = .ok e) : e.slots[owner]? = slots[owner]? := by
  cases live : liveAt slots i with
  | error why => simp [runOp, live, bind, Except.bind] at ran
  | ok value =>
    have out : (⟨true,slots.set! i none,release value mem⟩ : Effect) = e := by
      simpa [runOp, live, bind, Except.bind, pure, Except.pure] using ran
    subst e
    simpa [Array.set!_eq_setIfInBounds] using
      (Array.getElem?_setIfInBounds_ne (xs := slots) (a := none) distinct)

/-- Each step is a successful drop in the real word/owner interpreter.
    The sequence places no bound on the number or size of discarded values. -/
inductive DropsOutside (policy : RunPolicy) (owner : Nat) : Slots → Memory → Slots → Memory → Prop
  | nil : DropsOutside policy owner slots mem slots mem
  | cons (distinct : i ≠ owner) (ran : runOp policy slots mem (.drop i) = .ok e)
      (tail : DropsOutside policy owner e.slots e.mem final last) :
      DropsOutside policy owner slots mem final last

theorem discarding_observations {policy owner slots mem final last}
    (history : DropsOutside policy owner slots mem final last) : final[owner]? = slots[owner]? := by
  induction history with
  | nil => rfl
  | cons distinct ran _ ih => exact ih.trans (drop_other _ _ _ _ distinct ran)

end Vive.Core.TaskObservation
#print axioms Vive.Core.TaskObservation.protects_scope
#print axioms Vive.Core.TaskObservation.exact_view
#print axioms Vive.Core.TaskObservation.obligation_survives
#print axioms Vive.Core.TaskObservation.discarding_observations
