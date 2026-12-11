-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LenderNames
import Vive.Core.Check.PositionDeclarations
import Vive.Core.IR.RecordIndex
import Vive.Core.Check.CallAccess
import Vive.SourceSlots.Names

namespace Vive.Core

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
            let label := if a.name == SourceSlots.anonymousResult then s!"of type {a.ty.spelling}" else s!"'{a.name}'"
            s!"borrowed result {label} needs an explicit origin @input"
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
