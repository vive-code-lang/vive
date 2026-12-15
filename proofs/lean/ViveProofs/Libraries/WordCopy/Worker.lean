-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordCopy.Loop

namespace ViveProofs.Libraries.WordCopy

open Vive.Core Reference Library IndexedSort
variable {x : Input} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem dispatch (g : Layout q) (ok : fits x.w x.src x.dst x.n) :
    x.Runs p pol q m 5 (x.bank x.w) := by
  intro s
  refine Resident.testEq (g.down.site 5) rfl rfl x.srcFit x.dstFit ?_ ?_
  · intro same
    have id_ : Copied x.w x.w x.src x.dst 0 x.n := by rw [same];exact .identity _
    exact At.finish (g.down.site 6) (x.fields x.w) rfl ⟨x.w,rfl,rfl,.done ok id_⟩
  intro _
  refine At.lt (g.down.site 7) x.srcFit x.dstFit rfl rfl ?_ ?_
  · intro less
    refine At.write (g.down.site 8) 6 x.n.toUInt64 rfl ?_
    exact backward g ok (by omega) x.w x.n (by omega) (.empty _) s
  intro more
  refine At.write (g.down.site 18) 10 0 rfl ?_
  exact forward g ok (by omega) x.n x.w 0 (by omega) (.empty _) s

private theorem refuse (g : Layout q) (bad : ¬fits x.w x.src x.dst x.n) :
    x.Runs p pol q m 28 (x.bank x.w) := fun _ =>
  At.finish (g.down.site 28) (x.fields x.w) rfl ⟨x.w,rfl,rfl,.denied bad⟩

/-- Every word extent is admitted, including sums that do not
    fit in a word. The worker validates both ends before any write. -/
theorem worker (g : Layout q) (x : Input) :
    Produces p pol (Machine.frame q (x.fields x.w)) m (x.post m) := by
  let bank := x.bank x.w Bank.empty
  refine Produces.start g.down (n:=14) (s:=bank) ?_ rfl
  refine At.write (g.down.site 0) 5 x.w.size.toUInt64 rfl ?_
  refine Resident.testLE (g.down.site 1) x.fit x.width rfl rfl ?_ ?_
  · intro room
    have fit : x.w.size-x.n < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le ..) x.width
    refine At.bin (g.down.site 2) (subtract room) rfl ?_
    refine Resident.testLE (g.down.site 3) x.srcFit fit rfl rfl ?_ ?_
    · intro src
      refine Resident.testLE (g.down.site 4) x.dstFit fit rfl rfl ?_ ?_
      · intro dst
        exact At.rebase (dispatch (x:=x) g (by unfold fits;omega)) rfl
      intro bad
      exact At.rebase (refuse (x:=x) g (by unfold fits;omega)) rfl
    intro bad
    exact At.rebase (refuse (x:=x) g (by unfold fits;omega)) rfl
  intro bad
  exact At.rebase (refuse (x:=x) g (by unfold fits;omega)) rfl

end ViveProofs.Libraries.WordCopy
