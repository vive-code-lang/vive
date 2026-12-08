-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Active

namespace Vive.Core.Reference.ObjectCodec
variable {p : Checked} {f : Machine.Frame} {m : Memory} {s : ObjectShape}

/-- A completed primitive supplies its own operand witnesses. The
    postcondition describes the operation actually selected at this PC. -/
theorem Current.observedRead (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.read dst src idx s)) y n))
    (ran : runOp policy f.slots m (.object (.read dst src idx s)) = .ok out) :
    ∃ v i, readByteView f.slots src = .ok v ∧ readArg f.slots idx = .ok i ∧
      Reading s m v i.toNat f.slots (fun x => f.slots.set! dst (some x)) out := by
  obtain ⟨_, view, next⟩ := Result.bind_ok ran
  obtain ⟨_, index, _⟩ := Result.bind_ok next
  exact ⟨_, _, view, index, (here.read site view index).mp ran⟩

theorem Current.observedProject (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (ran : runOp policy f.slots m (.object (.project dst src idx pr)) = .ok out) :
    ∃ v i, readByteView f.slots src = .ok v ∧ readArg f.slots idx = .ok i ∧
      Reading pr.parent m v i.toNat f.slots (fun _ => f.slots.set! dst (some (.byteView (projection pr v i.toNat)))) out := by
  obtain ⟨_, view, next⟩ := Result.bind_ok ran
  obtain ⟨_, index, _⟩ := Result.bind_ok next
  exact ⟨_, _, view, index, (here.project site view index).mp ran⟩

theorem Current.observedWrite (here : Current p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.write dst idx src s)) y n))
    (ran : runOp policy f.slots m (.object (.write dst idx src s)) = .ok out) :
    ∃ v i, readByteView f.slots dst = .ok v ∧ readArg f.slots idx = .ok i ∧
      (((v.length ≤ i.toNat ∨ ¬v.external) ∧ out = ⟨false, f.slots, m⟩) ∨
        ((i.toNat < v.length ∧ v.external) ∧ ∃ item, liveAt f.slots src = .ok item ∧ Writable s item ∧
          Writing s m v i.toNat f.slots item out ∧ readObject s out.mem.regions[v.region]! (address s v i.toNat) = normalize s item)) := by
  obtain ⟨v, view, next⟩ := Result.bind_ok ran
  obtain ⟨i, index, end_⟩ := Result.bind_ok next
  refine ⟨v, i, view, index, ?_⟩
  dsimp only at end_
  split at end_
  · cases end_
    exact .inl ⟨by simp_all, rfl⟩
  · have bound : i.toNat < v.length ∧ v.external := by simp_all
    simp only [pure_bind] at end_
    obtain ⟨item, get, _⟩ := Result.bind_ok end_
    exact .inr ⟨bound, item, get, here.source site get, (here.write site view index get).mp ran,
      here.reload site view index get bound ran⟩

end Vive.Core.Reference.ObjectCodec
