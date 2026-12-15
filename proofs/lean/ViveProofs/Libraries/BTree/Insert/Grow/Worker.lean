-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Reserve
import ViveProofs.Libraries.BTree.Vacancy.Init

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}

def bank (v : Arena) (s : Bank) :=
  (((s.set 0 v.nodes.slot).set 1 v.links.slot).set 2 (some v.entries)).set 3 (reg v.cells.size)
def chosen (v : Arena) (s : Bank) :=
  ((bank v s).set 4 (reg (target v))).set 6 (reg (pages v))

private theorem allocate (g : Layout p q) (v : Arena) (ok : possible v) :
    ∀ s, At p pol q 7 4 m (chosen v s) (post v pol m) := by
  have fit := width ok.1
  intro s
  refine owner (g.body.site 4) v.nodes (space ok) rfl rfl rfl ?_ ?_
  · intro a yes
    refine owner (g.body.site 5) v.links fit rfl rfl rfl ?_ ?_
    · intro b grown
      refine reserve (x:=v.entries) (old:=v.cells.size) (grow:=fun n => .indexed v.n (IndexedBuffer.extend v.cells n none))
        (g.body.site 6) fit rfl rfl rfl (fun small => congrArg (Value.indexed v.n) (keep _ small)) rfl ?_ ?_
      · intro out done
        exact At.finish (g.body.site 7) (args (entries v ok) v.cells.size) rfl ⟨_,rfl,.done ok yes grown done⟩
      intro out no
      exact At.finish (g.body.site 8) (args (links v ok) v.cells.size) rfl ⟨_,rfl,.noEntries ok yes grown no⟩
    intro out no
    exact At.finish (g.body.site 8) (args (nodes v ok) v.cells.size) rfl ⟨_,rfl,.noLinks ok yes no⟩
  intro out no
  exact At.finish (g.body.site 8) (args v v.cells.size) rfl ⟨_,rfl,.noNodes ok no⟩

theorem worker (g : Layout p q) (v : Arena) :
    Produces p pol (Machine.frame q (args v v.cells.size)) m (post v pol m) := by
  let n := v.cells.size
  refine Produces.start g.body (n:=7) (s:=bank v Bank.empty) ?_ rfl
  refine Resident.testLE (g.body.site 0) (j:=limit) v.width (by decide) rfl rfl ?_ ?_
  · intro low
    have fit := width low
    have twice : n*2 < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fit
    refine At.bin (g.body.site 1) (show n.toUInt64 * 2=(n*2).toUInt64 by simp) rfl ?_
    refine Vacancy.Init.selectMax (g.body.site 2) twice (show 4<UInt64.size by decide) rfl rfl ?_
    obtain ⟨_,ran⟩ := Vacancy.Words.worker (m:=m) (pol:=pol) (p:=p) g.inner.down fit
    refine At.call g.target (g.body.site 3) (·.set 6 (Vacancy.Words.value (target v))) ran rfl (restore_set rfl) ?_
    by_cases good : Vacancy.Words.fits (target v)
    · simp only [good,decide_true,↓reduceIte,Vacancy.Words.value]
      exact At.rebase (allocate g v ⟨low,good⟩) rfl
    simp only [good,decide_false,Bool.false_eq_true,↓reduceIte]
    exact At.finish (g.body.site 8) (args v n) rfl ⟨_,rfl,.overflow (fun ok => good ok.2)⟩
  intro high
  exact At.finish (g.body.site 8) (args v n) rfl ⟨_,rfl,.overflow (fun ok => Nat.not_le_of_lt high ok.1)⟩

end ViveProofs.Libraries.BTree.Insert.Grow
