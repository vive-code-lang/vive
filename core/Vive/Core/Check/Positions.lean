-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FrameBoundary
import Vive.Core.Check.Lookup
import Vive.Core.ScopedRecords
import Vive.Core.Check.PlaceState

/-! Check the loans retained by slots, aggregate fields and call arguments. -/
namespace Vive.Core

open Check

/-- A matched position can name a descriptor projected from another
    product. Opening the position requires that descriptor in its
    active slot, even when the enclosing product has been rejoined. -/
def Check.readOpening (d : Proc) (s : Live) (i : Nat) : Result Unit := do
  requireState d s i true
  if let .loan roots := s[i]! then
    roots.roots.forM fun parent => requireState d s parent true

theorem Check.readOpening_source (ok : readOpening d s i = .ok u) : requireState d s i true = .ok () := by
  obtain ⟨_,yes,_⟩ := Result.bind_ok ok
  exact yes

def Check.newValue (d : Proc) (slot : Nat → Slot) (s : Live) (i : Nat) : Result Unit := do
  unless (slot i).canForget do requireState d s i false

namespace Check.TransferScope

/-- Resolve lenders and projections through one name table. Procedures
    with no declared origins never build the table. -/
abbrev resolveLoan (c : TransferScope) := declaredLoan c.decl

private def indexedLoan (c : TransferScope) (ns : LoanOrigin String) :
    Result (LoanOrigin Nat (Option Nat)) :=
  ns.mapM (fun name => requireSlot name c.names.get.val[name]?) (fun _ => none)

@[csimp] private theorem resolveLoan_eq : resolveLoan = indexedLoan := by
  funext c ns
  have same : (fun name => requireSlot name c.names.get.val[name]?) = slotIndex c.decl := by
    funext name
    rw [c.names.get.property,SlotNames.index_eq]
  simp only [indexedLoan,same,resolveLoan,declaredLoan]

end Check.TransferScope

def Check.borrowState (scope : TransferScope) (s : Live) (dst src : Nat) (field : Option Nat := none)
    (otherSources : List Nat := []) : Result SlotState := do
  let slot := scope.slot dst
  let some declared := slot.origins | return .fromOrigins src otherSources field
  let origins ← scope.resolveLoan declared
  let homes := WindowHomes.ofSlots scope.slot scope.program.records
  unless (src :: otherSources).all (homes.accepts slot.ty.isWindow s origins.roots) do
    throw s!"reference result '{slot.name}' must derive from '{String.intercalate "|" declared.roots}'"
  -- Preserve the *immediate* descriptor while it is live. The declared
  -- root establishes where this result may escape, but lending through
  -- a temporary must also suspend the temporary until its last use.
  if slot.ty.isWindow then return .fromOrigins src otherSources
  return .loan origins

/-- A nested position retains the wrapper's exact view or its declared field
    projection. Both associations are checked before native code is emitted. -/
def Check.nestedPositions (p : Program) (d : Proc) (s : Live) (wrapper root : Nat)
    (fields : List Nat) : Result (List (Nat × Nat)) := do
  -- An ordinary payload has no scope origin. This also avoids resolving
  -- the record for the common case of a plain anchored position.
  let members := fields.filter fun i => (slotAt d i).origins.isSome && !(slotAt d i).ty.isLoan
  if members.isEmpty then return []
  let .named name _ := (slotAt d wrapper).ty | throw "expected scoped wrapper"
  let r ← findRecord p name
  members.mapM fun inner => do
    let some childName := (slotAt d inner).exactRoot? | throw "nested position must name its exact view"
    let child ← slotIndex d childName
    if r.anchorField.isNone then ScopedRecords.checkSource (.borrowed child) root
    else
      let some (index, _) := r.rootProjection? p.records | throw "expected scoped projection"
      ScopedRecords.checkField s[child]! root index
    return (inner, child)

/-- The descriptor of a position must survive the transfer of its fields. -/
def Check.moveFields (s : Live) (dst : Nat) (fields : List Nat) :=
  fields.foldl (fun a i => mark a i false) (mark s dst false)

/-- Constructing a record or variant on a mutable descriptor needs sole access.
    Rejoining a partition restores the position in its own home. -/
def Check.requireParent (scope : TransferScope) (moved : Live) (dst parent : Nat) (restored : Bool) : Result Unit := do
  requireState scope.decl moved parent true
  if !restored && (scope.slot dst).ty.mutablePosition scope.program.records &&
      !ScopedRecords.canPackMutable moved scope.slot dst parent then
    throw "mutable record position requires sole access to its descriptor"

/-- A payload may borrow through an intermediate projection. Every path
    must reach the one view that remains live when this value changes hands. -/
def Check.checkPayloads (scope : TransferScope) (s : Live) (root : Nat) (fields : List Nat)
    (kind : String) : Result Unit := do
  for i in fields do
    if (scope.slot i).ty.isLoan && !CoveredBy.accepts (fun i => (scope.slot i).ty.isLoan) s [root] i then
      throw s!"{kind} payload must derive from '{(scope.slot root).name}'"

/-- A view is named by a field actually present in the payload. -/
@[inline] def Check.pairedField? (d : Proc) (fields : List Nat) (i : Nat) : Option (Nat × String) := do
  let member ← fields[i]?
  return (member, ← (slotAt d member).exactRoot?)

/-- Packing and unpacking route each nested position through its own declared
    view. The order comes from the two named fields, not their nominal types. -/
def Check.pairedMembers (p : Program) (d : Proc) (wrapper left right : Nat)
    (fields : List Nat) : Result (List (Nat × Nat)) := do
  let .named name _ := (slotAt d wrapper).ty | throw "expected paired record"
  let some roles := (← findRecord p name).productBindings left right | throw "expected paired fields"
  roles.mapM fun (i,root) => do
    let some (member,view) := pairedField? d fields i | throw "paired field must name its exact view"
    unless (← slotIndex d view) == root do throw "paired field belongs to a different view"
    return (member,root)

/-- Open the payload fields and retain an owning or scoped partition
    in its original home when the fields occupy that home's places. -/
def Check.openPayload (scope : TransferScope) (s : Live) (src : Nat) (fields : List Nat) (inplace : Bool) :
    Result Live := do
  let slot := scope.slot
  let p := scope.program
  let mut state := mark s src false
  if inplace then
    if let .named n _ := (slot src).ty then
      let r ← findRecord p n
      if keepsOwner r || r.isScoped then
        state := state.set! src (.partitioned ((List.range s.size).filter (s[src]!.retains ·)) (keepsOwner r))
  return fields.foldl (fun a i => mark a i true) state

/-- Establish the retained origins of positions and borrowed fields. -/
def Check.openPositions (scope : TransferScope) (s opened : Live) (src : Nat) (fields : List Nat) :
    Result Live := do
  let slot := scope.slot
  let p := scope.program
  let d := scope.decl
  if let some named := (slot src).origins then
    let origins ← scope.resolveLoan named
    let parent := origins.first
    if let .product _ second := origins then
      ScopedRecords.checkPair s[src]! parent second
      let bindings ← pairedMembers p d src parent second fields
      return bindings.foldl (fun held (member,root) => held.set! member (.borrowed root)) opened
    let nested ← nestedPositions p d s src parent fields
    let borrowed := fields.filter fun i => (slot i).ty.isLoan
    unless nested.isEmpty && borrowed.isEmpty do ScopedRecords.checkSource s[src]! parent
    let opened := nested.foldl (fun live (inner,child) => live.set! inner (.borrowed child)) opened
    return ← borrowed.foldlM (init := opened) fun live i => do return live.set! i (← borrowState scope s i parent)
  pure opened

/-- Resolve a formal origin into the caller's argument slots. -/
def Check.actualRoots (d : Proc) (args : List Nat) (ns : LoanOrigin String) :
    Result (LoanOrigin Nat (Option Nat)) :=
  ns.mapM (fun n => do return args[← slotIndex d n]!) (fun _ => none)

/-- A scoped position retains exactly its named view. A returned
    reference may lend through an intermediate descriptor. -/
@[inline] def Check.callLoan (scope : TransferScope) (s : Live) (available : Nat → Result Unit)
    (callee : Proc) (args : List Nat) (actual : Nat) (formal : Slot) (named : LoanOrigin String) : Result SlotState := do
  let origins ← actualRoots callee args named
  let parent := origins.first
  if (formal.ty.scopedRoots? scope.program.records).isNone then
    return ← borrowState scope s actual parent (otherSources := origins.roots.tail)
  let some actualRoots := (scope.slot actual).origins | throw "scoped actual must name its view"
  let actualOrigins ← scope.resolveLoan actualRoots
  if actualOrigins != origins then
    throw (if origins matches .product .. then "paired position belongs to a different ordered pair of views"
           else "scoped record belongs to a different view")
  if formal.live then
    match origins with
    | .product a b => ScopedRecords.checkPair s[actual]! a b
    | _ => ScopedRecords.checkSource s[actual]! parent
  available actual
  return .loan origins

@[inline] def Check.mutableLoans (scope : TransferScope) (pc : Nat) (s : Live)
    (bindings : List (Nat × Slot)) (actual : Nat) (formal : Slot) : Result Unit := do
  if formal.ty.byteCarrier == .mutbytes && SlotState.hasLoan s actual then
    let passed := bindings.filterMap fun (i,arg) =>
      if arg.live && arg.ty.mutablePosition scope.program.records then some i else none
    unless ScopedRecords.coversMutableLoans s actual passed.contains do
      throw (s!"mutable byte call would bypass a live record position on '{(scope.slot actual).name}'" ++
        scope.loanNote pc s (fun j st => st.retains actual && !passed.contains j))

end Vive.Core
