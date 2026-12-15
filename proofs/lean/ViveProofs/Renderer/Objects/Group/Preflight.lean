-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Placing
import ViveProofs.Renderer.Objects.Group.Packed
import ViveProofs.Renderer.Views.Group.Checks

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (childView)
open ObjectC.Machine (Match Holds Live Cells)
open Renderer.Views.Group (Windows)
variable {ctx : ObjectC.Machine.Scope} {site : C.Objects.Group.Invocation}
variable {xs : List Nat} {ws : List CallWindow} (e : Placement ctx site xs ws)
variable {s : Slots} {c : Cells} {a : Native.Argument} {j : Nat}
open Renderer.Views.Group (Defined Clear rejection testWindow)

/-- Window preparation reads parent descriptors and integer operands.
    Other live cells can carry opaque interface values. -/
structure WindowCells (ctx : ObjectC.Machine.Scope) (base : C.Objects.Machine.Bases) (m : Memory)
    (s : Slots) (c : Cells) : Prop where
  view : ∀ {i v size p}, readByteView s i = .ok v → ctx.kind i = .view size → ctx.home i = some p →
    ∃ d, ObjectC.logical d = v ∧ Live ctx.alignments base m d size ∧ C.Objects.Machine.descriptor ctx.vars c p = some d
  arg : ∀ {a t x}, readArg s a = .ok x → ctx.words.arg a = some t → ObjectC.Machine.Eval ctx c t .u64 x.toNat

theorem windowCells (st : Match ctx base m s c) : WindowCells ctx base m s c :=
  ⟨fun r k h => st.view r k h, fun r h => st.arg r h⟩

variable (st : WindowCells ctx base m s c) (ready : Windows s xs ws)

private def fitsAt (s : Slots) (a : Native.Argument) := ∀ w, a.window = some (w,true) → Transfers.fits s a.slot w

include e st ready in
private theorem one (hit : a ∈ e.plan) :
    let get := C.Objects.Machine.lookup ctx.vars c
    Defined get (tests ctx a) ∧ (Clear get (tests ctx a) ↔ fitsAt s a) := by
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp hit
  cases left : a.window with
  | none => simp [tests,left,Defined,Clear,fitsAt]
  | some win =>
    obtain ⟨w,test⟩ := win
    cases test
    · simp [tests,left,Defined,Clear,fitsAt]
    obtain ⟨kind,t,here,home,first,len,_⟩ := e.window pos left
    obtain ⟨v,i,n,seen,off,count⟩ := e.values pos left ready.2
    obtain ⟨d,same,_,view⟩ := st.view seen kind home
    have proof := testWindow (byteLength view) (st.arg off first) (st.arg count len)
    rw [show d.length.toNat = v.length from congrArg ByteView.length same] at proof
    simpa [tests,left,here,fitsAt,Transfers.fits,seen,off,count] using proof

include st ready in
/-- Read the short-circuit test in the caller's physical frame.
    A tested sibling can justify an omitted prefix test. -/
theorem checked :
    ∃ flag, site.rejected (C.Objects.Machine.lookup ctx.vars c) = some flag ∧
      (flag = false ↔ Transfers.Guards s e.plan) := by
  let get := C.Objects.Machine.lookup ctx.vars c
  have defined : Defined get site.tests := by
    intro x h
    rw [e.preflight] at h
    obtain ⟨a,mem,used⟩ := List.mem_flatMap.mp h
    exact (one e st ready mem).1 x used
  obtain ⟨flag,read,no⟩ := rejection defined
  refine ⟨flag,read,no.trans ?_⟩
  rw [e.preflight]
  constructor
  · intro clear a mem
    exact (one e st ready mem).2.mp (fun _ h => clear _ (List.mem_flatMap.mpr ⟨a,mem,h⟩))
  · intro fit x mem
    obtain ⟨a,used,h⟩ := List.mem_flatMap.mp mem
    exact (one e st ready used).2.mpr (fit a used) x h

include st ready in
theorem preflight :
    let get := C.Objects.Machine.lookup ctx.vars c
    (site.rejected get = some true ∧ prepareCall s xs ws = .ok none) ∨
    (site.rejected get = some false ∧ Transfers.Guards s e.plan ∧
      ∃ parents, prepareCall s xs ws = .ok (some (Transfers.enter s e.plan,parents))) := by
  obtain ⟨flag,eval,ok⟩ := checked e st ready
  cases flag
  · exact .inr ⟨eval,ok.mp rfl,(e.input.enter ready.1 ready.2).mp (ok.mp rfl)⟩
  · exact .inl ⟨eval,(e.input.reject ready.1 ready.2).mp (mt ok.mpr (by decide))⟩

end ViveProofs.Renderer.Objects.Group
