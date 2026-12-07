-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Stages
import Vive.Core.ExclusiveSlices.Parameters

/-! Ordinary authored procedures enter binding with no native leaf,
    method dispatch or generated map. The conditions on the initial
    formal profile select workers with a single published header. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Prepared
open ExclusiveSlices (NoChildren)

structure Ready (d : Proc) : Prop where
  context : Context d
  regular : Regular d
  flat : NoChildren d
  scalar : d.floatFamily = false

private def profile (q : Proc) := (q.nativeLeaf.isSome || q.isMethod,q.byteMap)

theorem ordinary (w : Linked.Worker v m d p) : Regular p ∧ p.byteMap = none := by
  obtain ⟨_,hd,sig,read⟩ := w.typed
  have same := congrArg profile (Body.finished read).header
  have orig := congrArg (fun q => profile (Linked.entry v w.input w.declaration w.source q)) sig.result
  have e : profile p = (false,none) := same.trans orig
  exact Prod.mk.inj e

theorem worker (w : Linked.AuthoredWorker ms v m d p) (h : NoChildren p) (scalar : p.floatFamily = false) : Ready p :=
  ⟨Prepared.worker w,(ordinary w.toWorker).1,h,scalar⟩

end ViveProofs.CoreSyntax.StorageOp.Bound
