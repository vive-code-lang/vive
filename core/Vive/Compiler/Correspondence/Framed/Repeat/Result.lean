-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Repeat.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Core.Reference.Library.Span
import Vive.Core.Range.Restoration

/-! The single expression replaces exactly its destination by the
    full buffer on acceptance. A refusal restores the caller's
    original slots. Both exits account for one allocation request. -/
namespace Vive.Compiler.Correspondence.Framed.Repeat
open Core Reference FrameOccupancy.Composition
open Core.Reference.Machine (Span)
open Library.BufferRepeat (full cost result)

def Places.replace (x : Places) (s : Slots) (ok : Bool) (n : UInt64) (seed : Reference.Value) :=
  if ok then s.set! x.dest (some (full n seed)) else s

private theorem restore (s : Slots) (inside : d < s.size) (apart : d ≠ i ∧ d ≠ j) :
    restoreArgs (moveArgs s [d,i,j]) [d,i,j] #[out,s[i]!,s[j]!] = s.set! d out := by
  apply Array.ext_getElem?
  intro k
  by_cases diff : d = k
  · subst k
    have put := Range.restore_last_actual (moveArgs s [d,i,j]) #[out,s[i]!,s[j]!] [] [i,j] d
      (by rwa [moveArgs_size]) (by simp [apart.1,apart.2])
    simpa [Array.set!_eq_setIfInBounds,inside] using put
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne diff]
    apply Range.restore_preserves_slot
    intro l pair
    simp [List.zipIdx_cons,Ne.symm diff] at pair
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private theorem same (s : Slots) (h : i < s.size) : s.set! i s[i]! = s := by
  rw [getElem!_pos s i h]
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

structure Reply (g : Checked) (policy : RunPolicy) (f : Machine.Frame) (ks : List Machine.Continuation)
    (m : Memory) (x : Places) (call : Call g) (n : UInt64) (v : Reference.Value) : Prop where
  qty : CallOperands.operand f.slots x.count = some (.word n)
  seed : CallOperands.operand f.slots x.seed = some v
  supplied : liveAt f.slots call.seed = .ok v
  bound : x.dest < f.slots.size
  resume :
    let (ok,after) := Reference.request policy m n.toNat
    ∃ steps ≤ cost ok n + 1, Span g policy steps (.next f ks m)
      (.next ⟨f.proc,if ok then call.yes else call.no,x.replace f.slots ok n v⟩ ks after)

theorem Selected.reply {f : Machine.Frame} {call : Call g} (site : Selected f.proc f.pc x call)
    (r : Resolved w s f.proc x) (now : Indexed.Current g f m)
    (path : Frame.Order.Actual g f.proc policy start f.pc f.slots log) :
    ∃ n v, Reply g policy f ks m x call n v := by
  obtain ⟨_,fits⟩ := now.slots
  obtain ⟨word,live,typed⟩ := site.usable (fits.realizes.size_eq.trans now.width)
  obtain ⟨_,qty,shape⟩ := fits.operand word
  cases shape with
  | @word n =>
    obtain ⟨v,seed⟩ := fits.live live
    have kind : Library.BufferRepeat.Seed call.worker.cert.val v := by
      intro selected
      obtain ⟨_,read,shape⟩ := fits.operand (typed selected)
      cases shape with
      | @word value => exact ⟨value,Except.ok.inj (seed.symm.trans read)⟩
    have known := CallOperands.available_holds (path.size.symm.trans now.width) path
    have count := (CallOperands.agrees_value site.count known).symm.trans (source_slot qty)
    have item := (CallOperands.agrees_value site.seed known).symm.trans (source_slot seed)
    refine ⟨n,v,count,item,seed,now.width.symm ▸ r.inside,?_⟩
    generalize req : Reference.request policy m n.toNat = a
    obtain ⟨ok,after⟩ := a
    let dst := f.slots[x.dest]!
    have passed : ((call.args x).map fun i => f.slots[i]!).toArray = Library.BufferRepeat.args dst n v := by
      simp [Call.args,Library.BufferRepeat.args,source_slot qty,source_slot seed,dst]
    have worker := call.worker.cert.property.returns (p:=g) (dst:=dst) kind req
    have span := Span.invoke (ks:=ks) call.worker site.instruction passed worker (Nat.le_refl 3)
    have out : restoreArgs (moveArgs f.slots (call.args x)) (call.args x) (Library.BufferRepeat.args (result dst ok n v) n v) =
        x.replace f.slots ok n v := by
      unfold Call.args Library.BufferRepeat.args Library.word
      rw [←source_slot qty,←source_slot seed,restore _ (now.width.symm ▸ r.inside) site.separate]
      cases ok
      · exact same _ (now.width.symm ▸ r.inside)
      · rfl
    rw [out] at span
    exact span

end Vive.Compiler.Correspondence.Framed.Repeat
