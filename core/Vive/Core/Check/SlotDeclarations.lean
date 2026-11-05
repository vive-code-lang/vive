import Vive.Core.ScopedRecords
import Vive.Core.Check.CallAccess

namespace Vive.Core

private def checkView (d : Proc) (s : Slot) (name : String) (root : Ty) : Result Unit := do
  let some parent := d.slots.find? (·.name == name) | throw s!"unknown scoped view '{name}'"
  let view := root.anchorView
  unless parent.ty == view do throw s!"scoped record '{s.name}' needs {view.spelling}"
  if d.args.any (·.name == s.name) then
    unless d.args.any (fun arg => arg.name == name && arg.live) && d.yes.contains name && d.no.contains name do
      throw s!"scoped argument '{s.name}' needs an incoming view on both exits"

/-- The declaration checker binds to the actual named slot with the required
    descriptor type. A position formal also requires that slot on both exits. -/
theorem Check.admitted_anchor_view {d : Proc} {s : Slot} {name : String} {root : Ty}
    (ok : checkView d s name root = .ok ()) :
    ∃ parent, d.slots.find? (·.name == name) = some parent ∧ parent.ty = root.anchorView ∧
      (d.args.any (·.name == s.name) = true →
       (d.args.any (fun arg => arg.name == name && arg.live) && d.yes.contains name && d.no.contains name) = true) := by
  cases found : d.slots.find? (·.name == name) with
  | none => simp [checkView, found, bind, Except.bind, pure, Except.pure, throw] at ok
  | some parent =>
    by_cases same : (parent.ty == root.anchorView) = true
    · refine ⟨parent, rfl, eq_of_beq same, ?_⟩
      intro formal
      simp [checkView, found, same, formal, bind, Except.bind, pure, Except.pure, throw] at ok
      obtain ⟨arg, member, named, live, yes, no⟩ := ok
      simp
      exact ⟨⟨⟨arg, member, named, live⟩, yes⟩, no⟩
    · simp [checkView, found, same, bind, Except.bind, pure, Except.pure, throw] at ok

private def liveTogether (d : Proc) (a b : Slot) : Bool :=
  (a.live && b.live) || (d.liveOnExit true a && d.liveOnExit true b) ||
    (d.liveOnExit false a && d.liveOnExit false b)

private def addMutablePosition (d : Proc) (earlier : List Slot) (s : Slot) : Result (List Slot) :=
  if earlier.any (fun a => a.loanFrom == s.loanFrom && liveTogether d a s) then
    .error "simultaneously live mutable positions require distinct descriptors"
  else .ok (s :: earlier)

/-- Two admitted positions on the same mutable descriptor never coexist at
    entry, on success, or on refusal. Transitions may use distinct slots. -/
theorem Check.mutable_positions_exclusive {d : Proc} {earlier after : List Slot} {a s : Slot}
    (admitted : addMutablePosition d earlier s = .ok after) (member : a ∈ earlier)
    (same : a.loanFrom = s.loanFrom) :
    ((a.live && s.live) || (d.liveOnExit true a && d.liveOnExit true s) ||
      (d.liveOnExit false a && d.liveOnExit false s)) = false := by
  change liveTogether d a s = false
  cases h : liveTogether d a s with
  | false => rfl
  | true =>
    have clash : earlier.any (fun b => b.loanFrom == s.loanFrom && liveTogether d b s) = true :=
      List.any_eq_true.mpr ⟨a, member, by simp [same, h]⟩
    simp [addMutablePosition, clash] at admitted

/-- Check the declared views, returned loans and initial state of procedure slots. -/
def Check.checkSlotDeclarations (p : Program) (d : Proc) : Result Unit := do
  let mut mutableArgs : List Slot := []
  for s in d.slots do
    match s.ty.scopedRoots? p.records with
    | some (.pair left right) =>
      let some first := s.loanFrom | throw s!"paired position '{s.name}' must name both exact views"
      let some second := s.secondView | throw s!"paired position '{s.name}' must name both exact views"
      unless s.otherOrigins.isEmpty do throw "a paired position must name both exact views"
      checkView d s first left
      checkView d s second right
    | some (.single root) =>
      unless s.otherOrigins.isEmpty && s.secondView.isNone do throw "a scoped record requires one exact shared view"
      let some src := s.loanFrom | throw s!"scoped record '{s.name}' must name its shared view"
      checkView d s src root
      if root == .mutbytes && d.args.any (·.name == s.name) then
        mutableArgs ← addMutablePosition d mutableArgs s
    | none =>
      if s.secondView.isSome then throw "an ordered pair of exact views requires a paired position"
  for a in d.args do
    if (a.ty.scopedRoots? p.records).isSome then continue
    if let some src := a.loanFrom then
      unless !a.live && ((a.ty matches .ref _ | .slice _) || a.ty.isByteView) && (d.yes.contains a.name || d.no.contains a.name) do
        throw s!"borrow source on '{a.name}' requires a vacant borrowed result"
      for origin in src :: a.otherOrigins do
        let some parent := d.args.find? (·.name == origin) | throw s!"unknown borrow source '{origin}'"
        let sourceOK := if a.ty.isByteView then a.ty.acceptsCallArg parent.ty else (parent.ty matches .ref _ | .slice _)
        unless parent.live && sourceOK && d.yes.contains origin && d.no.contains origin do
          throw (if a.ty.isByteView then s!"borrow source '{origin}' must be a compatible incoming byte view on both exits"
              else s!"borrow source '{origin}' must be an incoming reference or slice on both exits")
    else if a.ty.isBorrowed && !(a.live && d.yes.contains a.name && d.no.contains a.name) then
      throw s!"borrowed parameter '{a.name}' must remain live on both exits"
  for s in d.locals do
    if s.byteSource.isSome then
      unless s.ty == .bytes && s.live do throw "a byte initializer requires a live immutable view"
      unless s.byteSource.all (·.admitted d.args) do throw "a shared capture requires a live immutable byte parameter"
      continue
    if s.loanFrom.isSome && (s.ty.scopedRoots? p.records).isNone then
      throw "only borrowed results or scoped records can declare a borrow source"
    if s.live then throw s!"local '{s.name}' must start vacant"

end Vive.Core
