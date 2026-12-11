-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LenderNames
import Vive.Core.IR.PositionViews
import Vive.Core.IR.RecordIndex
import Vive.Core.Result.Lists
import Vive.Core.ScopedRecords
import Vive.Core.Check.CallAccess

namespace Vive.Core

@[inline] private def checkView (views : PositionViews) (s : Slot) (name : String) (root : Ty) : Result Unit := do
  let some parent := views.slot name | throw s!"unknown scoped view '{name}'"
  let view := root.anchorView
  unless parent.ty == view do throw s!"scoped record '{s.name}' needs {view.spelling}"
  if views.formal s.name then
    unless views.retained name do
      throw s!"scoped argument '{s.name}' needs an incoming view on both exits"

/-- The declaration checker binds to the actual named slot with the required
    descriptor type. A position formal also requires that slot on both exits. -/
theorem Check.admitted_anchor_view {d : Proc} {s : Slot} {name : String} {root : Ty}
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

private def liveTogether (d : Proc) (a b : Slot) : Bool :=
  (a.live && b.live) || (d.liveOnExit true a && d.liveOnExit true b) ||
    (d.liveOnExit false a && d.liveOnExit false b)

private def addMutablePosition (d : Proc) (earlier : List Slot) (s : Slot) : Result (List Slot) :=
  if earlier.any (fun a => decide (a.origins = s.origins) && liveTogether d a s) then
    .error "simultaneously live mutable positions require distinct descriptors"
  else .ok (s :: earlier)

/-- Two admitted positions on the same mutable descriptor never coexist at
    entry, on success, or on refusal. Transitions may use distinct slots. -/
theorem Check.mutable_positions_exclusive {d : Proc} {earlier after : List Slot} {a s : Slot}
    (admitted : addMutablePosition d earlier s = .ok after) (member : a ∈ earlier)
    (same : a.origins = s.origins) :
    ((a.live && s.live) || (d.liveOnExit true a && d.liveOnExit true s) ||
      (d.liveOnExit false a && d.liveOnExit false s)) = false := by
  change liveTogether d a s = false
  cases h : liveTogether d a s with
  | false => rfl
  | true =>
    have clash : earlier.any (fun b => decide (b.origins = s.origins) && liveTogether d b s) = true :=
      List.any_eq_true.mpr ⟨a, member, by simp [same, h]⟩
    simp [addMutablePosition, clash] at admitted

def Check.checkPositions (find : String → Option Record) (d : Proc) (slots : List Slot) : Result Unit := do
  let width := slots.countP fun s => s.origins.isSome && (s.ty matches .named .. | .destination _)
  PositionViews.withViews d width fun views => do
    let mut mutableArgs : List Slot := []
    for s in slots do
      match ScopedRecords.roots? find s.ty with
      | some (.pair left right) =>
        let some (first,second) := s.productRoots? | throw s!"paired position '{s.name}' must name both exact views"
        checkView views s first left
        checkView views s second right
      | some (.single root) =>
        let some src := s.exactRoot? | throw (if s.origins.isSome then "a scoped record requires one exact shared view" else s!"scoped record '{s.name}' must name its shared view")
        checkView views s src root
        if root.byteCarrier == .mutbytes && views.formal s.name then
          mutableArgs ← addMutablePosition d mutableArgs s
      | none =>
        if s.productRoots?.isSome then throw "an ordered pair of exact views requires a paired position"

/-- Only borrowed slots consult these masks. A wide scalar signature can
    therefore avoid building unused lookup tables for its two exits. -/
def Check.checkFormalLoans (find : String → Option Record) (d : Proc) : Result Unit :=
  let width := d.args.countP (·.ty.isBorrowed)
  d.withExitMasks width fun yes no =>
  d.withLenders width fun lender => do
    for a in d.args do
      if let some origins := a.origins then
        if (ScopedRecords.roots? find a.ty).isSome then continue
        unless !a.live && a.ty.isLoanResult && (yes a.name || no a.name) do
          throw s!"borrow source on '{a.name}' requires a vacant borrowed result"
        for origin in origins.roots do
          let some parent := lender origin | throw s!"unknown borrow source '{origin}'"
          let sourceOK := a.ty.acceptsLoanOrigin parent.ty
          let region := d.regionLender find a parent &&
            (!d.isMethod && d.nativeLeaf.all (· matches .linked _ | .region ..))
          unless parent.live && (sourceOK || region) && yes origin && no origin do
            throw (if a.ty.isWindow then s!"borrow source '{origin}' must be a compatible incoming view or edited allocation owner on both exits"
                else s!"borrow source '{origin}' must be an incoming reference or slice on both exits")
      else if a.ty.isBorrowed && !(a.live && yes a.name && no a.name) then
        throw (if !a.live && a.ty.isLoanResult then
            s!"borrowed result '{a.name}' needs an explicit origin @input"
          else s!"borrowed parameter '{a.name}' must remain live on both exits")

@[noinline] private def referenceNames (locals : List Slot) :=
  Thunk.mk fun _ => Std.HashSet.ofList ((locals.filter fun a => a.ty matches .ref _).map (·.name))

private theorem indexed_window (s : Slot) (args locals : List Slot) :
    s.sharedWindow args (fun n => (referenceNames locals).get.contains n) = s.localWindow args locals := by
  unfold Slot.localWindow
  congr 1
  funext n
  apply Bool.eq_iff_iff.mpr
  simp [referenceNames,Thunk.get,Std.HashSet.contains_ofList,List.any_eq_true,and_assoc,and_comm,and_left_comm]
  rfl

def Check.checkInitialLocals (find : String → Option Record) (d : Proc) (slots : List Slot) : Result Unit := do
  let names := referenceNames d.locals
  for s in slots do
    if s.origins.isSome && (ScopedRecords.roots? find s.ty).isNone &&
        !s.sharedWindow d.args (fun n => names.get.contains n) then
      throw "a local borrow source requires a scoped record, bytes with shared lenders, or a slice with shared input lenders"
    if s.byteSource.isSome then
      unless s.ty == .bytes && s.live do throw "a byte initializer requires a live immutable view"
      unless s.byteSource.all (·.admitted d.args) do
        throw (match s.byteLiteral.bind (·.linked) with
          | some (name,_) => s!"no package data declaration for '{name}'"
          | none => "a shared capture requires a live immutable byte parameter")
      continue
    if s.live then throw s!"local '{s.name}' must start vacant"

/-- Check the declared views, returned loans and initial state of procedure slots. -/
@[inline] def Check.checkSlotDeclarations (p : Program) (d : Proc)
    (index : RecordIndex p.records := .direct _) : Result Unit := do
  checkPositions index.val d d.slots
  checkFormalLoans index.val d
  checkInitialLocals index.val d d.locals

/-- A local with storage at entry is initialized from an immutable
    byte source. Scoped records, shared byte windows and slices can declare lenders. -/
structure Check.InitialLocal (rs : List Record) (d : Proc) (s : Slot) : Prop where
  origin : s.ty.scopedRoots? rs = none → s.origins = none ∨ s.localWindow d.args d.locals
  live : s.live = s.byteSource.isSome
  admitted : s.byteSource.all (·.admitted d.args)
  bytes : s.byteSource.isSome → s.ty = .bytes

theorem Check.initial_checked (done : Check.checkInitialLocals (findDecl? rs Record.name) d slots = .ok ()) :
    ∀ s ∈ slots, Check.InitialLocal rs d s := by
  unfold Check.checkInitialLocals at done
  obtain ⟨_,loop,_⟩ := Result.bind_ok done
  refine Result.each loop ?_
  intro s prev ack step
  simp only [indexed_window] at step
  split at step
  · contradiction
  rename_i source
  have origin : s.ty.scopedRoots? rs = none → s.origins = none ∨ s.localWindow d.args d.locals := by
    intro plain
    by_cases ok : s.localWindow d.args d.locals
    · exact .inr ok
    exact .inl (by simpa [plain,ok] using source)
  simp only [pure_bind] at step
  split at step
  · rename_i present
    split at step <;> try contradiction
    rename_i typed
    split at step <;> try contradiction
    rename_i valid
    obtain ⟨bytes,lives⟩ := Bool.and_eq_true_iff.mp typed
    exact ⟨⟨_,(Except.ok.inj step).symm⟩,origin,lives.trans present.symm,valid,fun _ => eq_of_beq bytes⟩
  · rename_i missing
    split at step <;> try contradiction
    rename_i vacant
    have empty : s.byteSource = none := by simpa using missing
    exact ⟨⟨_,(Except.ok.inj step).symm⟩,origin,by simp [empty,vacant],by simp [empty],by simp [empty]⟩

theorem Check.declared_checks {p : Program} {index : RecordIndex p.records}
    (done : Check.checkSlotDeclarations p d index = .ok ()) :
    let find := findDecl? p.records Record.name
    checkPositions find d d.slots = .ok () ∧ checkFormalLoans find d = .ok () ∧
      checkInitialLocals find d d.locals = .ok () := by
  unfold checkSlotDeclarations at done
  rw [index.lookup_eq] at done
  obtain ⟨_,positions,done⟩ := Result.bind_ok done
  obtain ⟨_,formals,locals⟩ := Result.bind_ok done
  exact ⟨positions,formals,locals⟩

theorem Check.initial_locals (done : Check.checkSlotDeclarations p d = .ok ()) :
    ∀ s ∈ d.locals, Check.InitialLocal p.records d s :=
  initial_checked (declared_checks done).2.2

end Vive.Core
