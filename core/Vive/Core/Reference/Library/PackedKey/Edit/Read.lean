-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Edit.Rows

namespace Vive.Core.Reference.Library.PackedKey.Edit
open Adapter

private def worker (p : Checked) (s : tree.Leaf) : Summarize (world s) p := fun q f m => do
  if h : s.out.active ∧ f=lead s.out false then
    let c ← Blend.certify? p q
    return ⟨true,lead s.out true,m,c.cost,false,fun x => by
      unfold entry;dsimp only
      rw [h.2,leading x h.1,leading x h.1]
      exact c.executes (front x h.1),by intro no;contradiction⟩
  if h : s.out=.two ∧ f=trail false then
    let c ← Blend.certify? p q
    return ⟨true,trail true,m,c.cost,false,fun x => by
      unfold entry;dsimp only
      rw [h.2,trailing x h.1,trailing x h.1]
      exact c.executes (back x h.1),by intro no;contradiction⟩
  none

def paths (p : Checked) : Cases Request.spec tree.Leaf F Part p where
  all := tree.leaves.attach
  covers := by intro k; simp
  classify := Formula.choose tree values
  world := world
  pattern s := pattern s.out
  meaning := meaning
  reader s := {Formula.reader p values tree s with
    primitive:=structured? (fun (x : Input s) => symbols x.val)
    worker:=worker p s}

def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q
end Vive.Core.Reference.Library.PackedKey.Edit
