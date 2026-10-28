-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Syntax
import Vive.Values.Run

namespace Vive.Values.TaskObservation
open Reference

private def named (s : String) : Ty := .named s []
private def source := (parseProgram [
    ("compaction.vive", include_str "../../../std/compaction.vive"),
    ("owned_vector.vive", include_str "../../../std/owned_vector.vive"),
    ("scope.vive", include_str "scope.vive"),
    ("client.vive", include_str "client.vive")] >>= check).toOption

/-- Check the actual library declarations and the closing operation's two exits. -/
private def shape (p : Checked) : Bool := Id.run do
  let openGroup := named "TaskScope"
  let closing := named "ClosingScope"
  let observations := [named "Observation", named "Observations"]
  let some close := p.findProc? "scope_close" | return false
  let [old,new] := close.decl.args | return false
  let some finish := p.findProc? "scope_finish" | return false
  let [rest] := finish.decl.args | return false
  return openGroup.dropParams p.records == none && closing.dropParams p.records == none &&
    observations.all (fun t => t.scopeRoot? p.records == some openGroup && t.dropParams p.records == some []) &&
    old.ty == openGroup && old.live && !close.decl.liveOnExit true old && !close.decl.liveOnExit false old &&
    new.ty == closing && !new.live && !close.decl.liveOnExit true new && close.decl.liveOnExit false new &&
    rest.ty == closing && rest.live && !finish.decl.liveOnExit true rest && finish.decl.liveOnExit false rest

#guard source.any shape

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

end Vive.Values.TaskObservation
#print axioms Vive.Values.TaskObservation.protects_scope
#print axioms Vive.Values.TaskObservation.exact_view
#print axioms Vive.Values.TaskObservation.obligation_survives
#print axioms Vive.Values.TaskObservation.discarding_observations
