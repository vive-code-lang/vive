-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RangeReference
import Vive.Core.Native.ObjectC.Partition.Pack

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

variable {ctx : Scope}

theorem kept (raw : Machine.Change c idx given t) (different : idx ≠ some i) : t[i]? = c[i]? := by
  cases raw with
  | same => rfl
  | set _ => exact Array.getElem?_setIfInBounds_ne (fun eq => different (congrArg some eq))

private theorem discardedWrite {s : Slots} {i : Nat} (ignored : ctx.discarded i)
    (old : ∀ v, s[i]?.join = some v → Discarded ctx i v) (dst : Nat) (x : UInt64) :
    ∀ v, (s.set! dst (some (.word x)))[i]?.join = some v → Discarded ctx i v := by
  intro v hit
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit
    · exact ⟨ignored,x,(Option.some.inj hit).symm⟩
    · contradiction
  · exact old v hit

private theorem discardedDivision (ignored : ctx.discarded i)
    (old : ∀ v, s[i]?.join = some v → Discarded ctx i v) (division : op matches .divmod ..)
    (ran : runOp policy s m op = .ok result) :
    ∀ v, result.slots[i]?.join = some v → Discarded ctx i v := by
  cases op <;> try contradiction
  case divmod q r a b =>
    obtain ⟨x,rx,remaining⟩ := Result.bind_ok ran
    obtain ⟨y,ry,_⟩ := Result.bind_ok remaining
    by_cases zero : y = 0 <;> simp [runOp,rx,ry,zero,bind,Except.bind,pure,Except.pure] at ran <;> cases ran
    · exact old
    · exact discardedWrite ignored (discardedWrite ignored old q (x/y)) r (x%y)

theorem carryWith (prev : Ready ctx (phase p pc) s c) (move_ : retains ctx p pc (.step op y n))
    (ran : runOp policy s m op = .ok result) (home : ∀ row, phase p pc = some row → stable row op → t[row.owner]? = c[row.owner]?) :
    Ready ctx (phase p (if result.ok then y else n)) result.slots t := by
  obtain ⟨suffix_,unchanged,next⟩ := move_
  let divides (ins : Core.Op) := ins matches .divmod ..
  have atSlot (i : Nat) (hi : i ∈ suffix ctx) :
      result.slots[i]? = s[i]? ∨ (divides op ∧ ctx.discarded i ∧ i ∉ (phase p pc).elim [] Layout.slots) := by
    rcases suffix_ i hi with fixed | ⟨loan,away⟩ | ignored
    · exact .inl (Range.preservesSlot_sound ran fixed)
    · cases op <;> try contradiction
      case borrow dst src path =>
        obtain ⟨_,_,done⟩ := Result.bind_ok ran
        cases done
        have ne : dst ≠ i := by simpa [Machine.writesSlot] using away
        exact .inl (by simp [ne])
    · exact .inr ignored
  rw [next]
  constructor
  · intro i hi no
    rcases atSlot i hi with fixed | ⟨div,ignored,_⟩
    · rw [fixed]
      exact prev.1 i hi no
    · exact discardedDivision ignored (prev.1 i hi no) div ran
  · intro row whose
    obtain ⟨form,none,data,values,slot,size,packed,fields⟩ := prev.2 row whose
    rw [whose] at unchanged
    have same : stable row op := unchanged
    refine ⟨form,by rw [Range.preservesSlot_sound ran same.1]; exact none,
      data,values,by rw [home row whose same]; exact slot,size,packed,fields.1,?_⟩
    intro j i pos
    have mem := List.mem_of_getElem? pos
    rw [(atSlot _ (form.hidden _ mem)).resolve_right (by simp [whose,mem])]
    exact fields.2 _ _ pos

theorem carry (prev : Ready ctx (phase p pc) s c) (move_ : retains ctx p pc (.step op y n))
    (ran : runOp policy s m op = .ok result) (change : Machine.Change c (Machine.writesSlot op) g t) :
    Ready ctx (phase p (if result.ok then y else n)) result.slots t :=
  carryWith prev move_ ran (fun _ _ same => kept change same.2)

end Vive.Core.Native.ObjectC.Partition
