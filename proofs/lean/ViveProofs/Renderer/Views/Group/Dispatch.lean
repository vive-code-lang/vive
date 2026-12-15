-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Image
import ViveProofs.Renderer.Views.Group.Facts
import Vive.Core.Range.Observations

/-! The typed parameters supply all operands of the C prologue.
    Entering the specialized body establishes its assumptions on the
    original source frame, before any loop can modify a bound. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {proc : CheckedProc} {args : Slots}

def holds (s : Slots) (g : Nat × Nat) := decide (Range.word s g.2 ≤ Range.extent s g.1)
def Allowed (gs : Gates) (s : Slots) := gs.all (holds s) = true

theorem wordInput (src : Inputs rs d args) (yes : (d.args[k]?).any (fun a => a.live && a.ty == .word)) :
    ∃ w, readArg args (.reg k) = .ok w := by
  cases h : d.args[k]? with
  | none => simp [h] at yes
  | some t =>
    simp [h] at yes
    obtain ⟨x,hx,shape⟩ := src.stored _ _ h yes.1
    rw [yes.2] at shape
    cases shape
    rename_i w
    rw [CallInventory.value_eq_join] at hx
    exact ⟨w,by simp only [readArg,liveAt,hx,bind,Except.bind,pure,Except.pure]⟩

theorem viewInput (src : Inputs rs d args) (yes : (d.args[k]?).any (fun a => a.live && a.ty.isByteView)) :
    ∃ v, liveAt args k = .ok (.byteView v) := by
  cases h : d.args[k]? with
  | none => simp [h] at yes
  | some t =>
    simp [h] at yes
    obtain ⟨x,hx⟩ := src.views _ _ h yes.1 yes.2
    rw [CallInventory.value_eq_join] at hx
    exact ⟨x,by simp only [liveAt,hx]⟩

private theorem entry {v : Value} (h : liveAt args k = .ok v) : (entrySlots proc args)[k]? = args[k]? :=
  Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp (Workers.live_cell h)).1

private theorem evaluates (src : Inputs rs proc.decl args) (st : Storage n m args c)
    (tests : Conditions proc.decl vars cond_ gs) :
    Renderer.Test (C.Views.lookup vars c) cond_ (gs.all (holds (entrySlots proc args))) := by
  induction tests with
  | @bound i x j y l r live =>
    obtain ⟨w,read⟩ := wordInput src live.2
    obtain ⟨v,view_⟩ := viewInput src live.1
    obtain ⟨d,found,enc,_⟩ := st.view (show readByteView args j = .ok v by simp [readByteView,view_,bind,Except.bind,pure,Except.pure])
    have size : Workers.WordVal (C.Views.lookup vars c) y d.len := by
      unfold ViewC.length at r
      split at r
      · exact sizeField (by simp [C.Views.getView,r,found])
      · contradiction
    have eval := (asWord (st.arg read l)).le (asWord size)
    obtain ⟨value,word_,_⟩ := Result.bind_ok read
    have lim := (Range.word_eq (entry (proc := proc) word_)).trans (Range.seen read)
    have length : Range.extent (entrySlots proc args) j = v.length := by
      rw [Range.extent_eq (entry view_)]
      simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,view_,Except.toOption]
    simp only [List.all_cons,List.all_nil,Bool.and_true,holds,lim,length]
    simpa [←enc.length,UInt64.le_iff_toNat_le] using eval
  | both _ _ l r => simpa using eval_and l r

theorem choice (im : Image p root sym unit cfg extraRule) (mem : f ∈ im.all) (no : f.gates = [])
    (src : Inputs rs f.proc.decl args) (st : Storage f.worker.params.length m args c) :
    ∃ g ∈ im.all, C.Views.Program.select (C.Views.Program.resolve unit.definitions) f.definition.func c = some g.worker ∧
      Interface f g ∧ Allowed g.gates (entrySlots f.proc args) := by
  cases im.choices f mem with
  | plain absent => exact ⟨f,mem,by simp [C.Views.Program.select,absent],.refl _,by simp [Allowed,no]⟩
  | @guarded tail seen g found name plain style probe =>
    have test_ := condition (evaluates src st probe)
    have picked := g.definition.selected
    have got : C.Views.Program.resolve unit.definitions tail.target = some g.definition.func :=
      (congrArg (C.Views.Program.resolve unit.definitions) name.symm).trans picked
    cases value : g.gates.all (holds (entrySlots f.proc args)) with
    | false =>
      exact ⟨f,mem,by simp [C.Views.Program.select,seen,test_,value],.refl _,by simp [Allowed,no]⟩
    | true =>
      exact ⟨g,found,by simp [C.Views.Program.select,seen,test_,value,got,plain,style.params,guard],style,value⟩

end ViveProofs.Renderer.Views.Group
