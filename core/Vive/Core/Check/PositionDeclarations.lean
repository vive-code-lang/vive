-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.MutablePositions
import Vive.Core.Result.Lists
import Vive.Core.ScopedRecords

namespace Vive.Core.Check

@[inline] private def checkView (views : PositionViews) (s : Slot) (name : String) (root : Ty) : Result Unit := do
  let some parent := views.slot name | throw s!"unknown scoped view '{name}'"
  let view := root.anchorView
  unless parent.ty == view do throw s!"scoped record '{s.name}' needs {view.spelling}"
  if views.formal s.name then
    unless views.retained name do
      throw s!"scoped argument '{s.name}' needs an incoming view on both exits"

/-- The declaration checker binds to the actual named slot with the required
    descriptor type. A position formal also requires that slot on both exits. -/
theorem admitted_anchor_view {d : Proc} {s : Slot} {name : String} {root : Ty}
    (ok : checkView (PositionViews.direct d) s name root = .ok ()) :
    ∃ parent, d.slots.find? (·.name == name) = some parent ∧ parent.ty = root.anchorView ∧
      (d.args.any (·.name == s.name) = true →
       (d.args.any (fun arg => arg.name == name && arg.live) && d.yes.contains name && d.no.contains name) = true) := by
  unfold checkView PositionViews.direct PositionViews.retained at ok
  cases found : d.slots.find? (·.name == name) with
  | none => simp [found, bind, Except.bind, pure, Except.pure, throw] at ok
  | some parent =>
    by_cases same : (parent.ty == root.anchorView) = true
    · refine ⟨parent, rfl, eq_of_beq same, ?_⟩
      intro formal
      simp [found, same, formal, bind, Except.bind, pure, Except.pure, throw] at ok
      obtain ⟨arg, member, named, live, yes, no⟩ := ok
      simp
      exact ⟨⟨⟨arg, member, named, live⟩, yes⟩, no⟩
    · simp [found, same, bind, Except.bind, pure, Except.pure, throw] at ok

/-- A formal position on mutable bytes claims its exact descriptor
    at each boundary where it is live. Other positions need no claim. -/
@[inline] def checkPosition (find : String → Option Record) (views : PositionViews) (s : Slot) :
    Result (Option String) := do
  match ScopedRecords.roots? find s.ty with
  | some (.pair left right) =>
    let some (first,second) := s.productRoots? | throw s!"paired position '{s.name}' must name both exact views"
    checkView views s first left
    checkView views s second right
    return none
  | some (.single root) =>
    let some src := s.exactRoot? | throw (if s.origins.isSome then "a scoped record requires one exact shared view" else s!"scoped record '{s.name}' must name its shared view")
    checkView views s src root
    return if root.byteCarrier == .mutbytes && views.formal s.name then some src else none
  | none =>
    if s.productRoots?.isSome then throw "an ordered pair of exact views requires a paired position"
    return none

def checkPositions (find : String → Option Record) (d : Proc) (slots : List Slot) : Result Unit := do
  let width := slots.countP fun s => s.origins.isSome && (s.ty matches .named .. | .destination _)
  PositionViews.withViews d width fun views => do
    let mut held : MutablePositions := {}
    for s in slots do
      if let some src ← checkPosition find views s then
        held ← held.add src s (views.yes s.name) (views.no s.name)

def CheckedPosition (find : String → Option Record) (views : PositionViews) (s : Slot) (held : MutablePositions) :=
  ∃ dest, checkPosition find views s = .ok dest ∧ ∀ src, dest = some src → held.Registered views src s

/-- Every individual check succeeded, and all exclusive claims hold
    together in the final table. -/
theorem registered_positions (checked : checkPositions find d slots = .ok ()) :
    ∃ held, ∀ s ∈ slots, CheckedPosition find (.direct d) s held := by
  unfold checkPositions at checked
  obtain ⟨held,run,_⟩ := Result.bind_ok checked
  refine ⟨held,fun s mem => Result.forIn_keeps run (CheckedPosition find (.direct d) s) (.inr mem) ?_⟩
  intro t prev ack ok
  obtain ⟨owner,read,ok⟩ := Result.bind_ok ok
  cases owner with
  | none =>
    cases ok
    refine ⟨_,rfl,?_⟩
    rintro (known | rfl)
    · exact known
    · exact ⟨none,read,by simp⟩
  | some src =>
    obtain ⟨after,added,ok⟩ := Result.bind_ok ok
    cases ok
    refine ⟨after,rfl,?_⟩
    rintro (⟨dest,prior,known⟩ | rfl)
    · exact ⟨dest,prior,fun n eq => MutablePositions.registers added (.inl (known n eq))⟩
    · exact ⟨some src,read,fun n eq => MutablePositions.registers added (.inr ⟨Option.some.inj eq,rfl⟩)⟩

end Vive.Core.Check
