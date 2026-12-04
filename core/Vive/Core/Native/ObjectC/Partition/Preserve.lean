-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Pack

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

variable {ctx : Scope}

private theorem keeps (raw : runOp policy s m op = .ok out) (safe : Range.preservesSlot i op) :
    out.slots[i]? = s[i]? := by
  obtain ⟨_,known,away_⟩ := Range.preservesSlot_on_edge safe out.ok
  exact Range.reference_writes raw known _ away_

private theorem kept (raw : Machine.Change c idx given t) (different : idx ≠ some i) : t[i]? = c[i]? := by
  cases raw with
  | same => rfl
  | set _ => exact Array.getElem?_setIfInBounds_ne (fun eq => different (congrArg some eq))

theorem carryWith (prev : Ready ctx (phase p pc) s c) (move_ : retains ctx p pc (.step op y n))
    (ran : runOp policy s m op = .ok result) (home : ∀ row, phase p pc = some row → stable row op → t[row.owner]? = c[row.owner]?) :
    Ready ctx (phase p (if result.ok then y else n)) result.slots t := by
  obtain ⟨suffix_,unchanged,next⟩ := move_
  rw [next]
  constructor
  · intro i hi no
    rw [keeps ran (suffix_ i hi)]
    exact prev.1 i hi no
  · intro row whose
    obtain ⟨form,none,data,values,slot,size,packed,fields⟩ := prev.2 row whose
    rw [whose] at unchanged
    have same : stable row op := unchanged
    refine ⟨form,by rw [keeps ran same.1]; exact none,
      data,values,by rw [home row whose same]; exact slot,size,packed,fields.1,?_⟩
    intro j i pos
    rw [keeps ran (suffix_ _ (form.hidden _ (List.mem_of_getElem? pos)))]
    exact fields.2 _ _ pos

theorem carry (prev : Ready ctx (phase p pc) s c) (move_ : retains ctx p pc (.step op y n))
    (ran : runOp policy s m op = .ok result) (change : Machine.Change c (Machine.writesSlot op) g t) :
    Ready ctx (phase p (if result.ok then y else n)) result.slots t :=
  carryWith prev move_ ran (fun _ _ same => kept change same.2)

end Vive.Core.Native.ObjectC.Partition
