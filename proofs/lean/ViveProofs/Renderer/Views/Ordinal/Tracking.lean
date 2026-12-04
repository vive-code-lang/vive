-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Hoisted.Region

/-! An active worker holds the certificates for its cloned
    traversal regions and its flag-guarded traversal regions.
    Both advance on each original edge, including a completed call. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Vive.C.Views (Worker Block)
open Vive.C.Views.Control (Attached)
variable {q : CheckedProc} {w : Worker} {b : Block}

structure Tracking (q : CheckedProc) (w : Worker) (policy : RunPolicy) (loc : String) (pc : Nat) (s : Slots) (cs : Vive.C.Views.Slots) : Prop where
  counted : Running q w policy loc pc s cs
  flags : Hoisted.Running q w policy loc pc s cs

namespace Tracking

theorem begin_ (q : CheckedProc) (w : Worker) (policy : RunPolicy) (s : Slots) : Tracking q w policy w.entry 0 s cs :=
  ⟨Running.begin_ q w policy s,fun r mem => False.elim (r.start mem)⟩

theorem more (old : Tracking q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some b) (edge : dst ∈ b.targets) (simple : regular b)
    (keep : primary b → Iteration.Keeps w.vars cs out)
    (step : RawStep q policy pc s k t) : Tracking q w policy dst k t out :=
  ⟨old.counted.more here fetch edge simple keep step,old.flags.more here fetch edge simple keep step⟩

theorem batch (old : Tracking q w policy loc pc s cs) (here : Attached w loc pc)
    (fetch : w.fetch loc = some (.calculation (.batch x))) (edge : dst ∈ (Block.calculation (.batch x)).targets) :
    Tracking q w policy dst pc s out :=
  ⟨old.counted.batch here fetch edge,Hoisted.Running.absent fetch edge rfl⟩

theorem pair (fetch : w.fetch loc = some (.product prod)) (edge : dst ∈ (Block.product prod).targets) :
    Tracking q w policy dst k t out :=
  ⟨Running.pair fetch edge,Hoisted.Running.absent fetch edge rfl⟩

theorem mark (fetch : w.fetch loc = some (.mark tag)) (flags : Hoisted.Running q w policy tag.target pc s out) :
    Tracking q w policy tag.target pc s out := by
  refine ⟨?_,flags⟩
  intro r mem
  rcases fence_ r fetch (.head _) mem with ⟨_,bad,_⟩ | ⟨_,bad⟩ <;> cases e : r.cells <;> rw [e] at bad <;> contradiction

end Tracking

end ViveProofs.Renderer.Views.Ordinal
