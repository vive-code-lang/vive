-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Actions
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Scheme

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

private def paths [DecidableEq Instr] (p : Checked) : Flow.Flexible (scheme (α:=α)) p where
  all := Phase.all
  covers := Phase.covers
  reader t :=
    { compare := compare t
      calculate := fun f a b => some (calc_ t f a b)
      primitive := primitive t
      worker := worker p t }
  sound := sound

structure Kernel (α : Type) [Resident α] (p : Checked) (proc : CheckedProc) where
  vacant : VacantLocals proc 11
  proof : Flow.Proof (scheme (α:=α)).invariant p proc
def inspect [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Kernel α p proc) :=
  if h : VacantLocals proc 11 then (Flow.Flexible.certify? (paths p) proc).map (Kernel.mk h) else none

theorem Kernel.runs (g : Kernel α p proc) (x : Input α .start) :
    Returns p x.val.policy (g.proof.rate*5) (Machine.frame proc (args x.val x.val.deq.image.storage none))
      x.val.mem true (result x.val).out x.val.mem := by
  let src := (scheme (α:=α)).invariant.state ⟨.start,x⟩
  have raw : Returns p x.val.policy (g.proof.rate*budget .start x)
    ⟨proc,src.pc,src.frame⟩ x.val.mem true (result x.val).out x.val.mem := g.proof.runs ⟨.start,x⟩
  have few : budget .start x ≤ 5 := by
    have n := bounded (v:=x.val.deq) (k:=x.val.rest) x.val.dir
    change 2+pieces x.val.dir x.val.deq x.val.rest ≤ 5;omega
  rw [Machine.frame,entry_vacant_locals g.vacant]
  exact raw.extend (Nat.mul_le_mul_left g.proof.rate few)

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
