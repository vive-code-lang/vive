-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Wiring.Passing

/-!
# Restoring physical objects after a numeric call

The returned child parameter row provides the object at each
passed pointer. Value parameters stay in the caller, using the
fact that their supplied logical values were retained. Unpassed
positions retain their objects and slots.
-/

namespace ViveProofs.Renderer.Floating.Wiring

open Vive.Core Reference
open Vive.C.Scalar (Store Invocation)
open Reference.SlotTransfer
open Native.FloatingC.Wiring (Layout)

variable {w : Layout} {s out : Slots} {store result : Store}

def Preserved (w : Layout) (s out : Slots) := ∀ (j : Nat) param, w.params[j]? = some param → w.site.borrowed j param = false →
  out[j]? = (gatherArgs s w.args)[j]?

def Supplied (w : Layout) (s out : Slots) := ∀ (j : Nat) param, w.params[j]? = some param → w.site.borrowed j param = false →
  ∀ v, out[j]? = some (some v) → (gatherArgs s w.args)[j]? = some (some v)

theorem restore_supplied (wires : w.Connected kept) (parent : Physical w s store)
    (child : Cells w.params out result) (room : w.args.length ≤ out.size) (same : Supplied w s out) :
    Physical w (restored s w.args out) (w.site.restore w.addr store result) := by
  refine ⟨parent.distinct, ?_, ?_⟩
  · intro i v hit
    simpa [restored,restoreArgs_size,moveArgs_size] using parent.inside hit
  intro i v var
  by_cases passed : i ∈ w.args
  · obtain ⟨j,pos,write⟩ := received (out := out) passed (parent.inside var)
    have eq := write (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp pos).1 room)
    obtain ⟨path⟩ := Layout.route wires pos
    cases Option.some.inj (var.symm.trans path.from_)
    simp only [eq,Invocation.restore,path.referent]
    cases pointer : w.site.borrowed j path.child
    · obtain ⟨bits,stored,holds⟩ := parent.cells _ _ path.from_
      refine ⟨bits,stored,fun value n ready repr => holds value n ?_ repr⟩
      rw [← actuals_slot pos (parent.inside path.from_)]
      exact same _ _ path.into pointer value ready
    · rw [path.valid.1]
      exact Flow.Carries.local_ (child _ _ path.into)
  · simp only [outside passed, Invocation.restore,Layout.separate wires parent.distinct var passed]
    exact parent.cells i v var

theorem restore (wires : w.Connected kept) (parent : Physical w s store)
    (child : Cells w.params out result) (room : w.args.length ≤ out.size) (same : Preserved w s out) :
    Physical w (restored s w.args out) (w.site.restore w.addr store result) :=
  restore_supplied wires parent child room fun j x pos val _ has => (same j x pos val).symm.trans has

end ViveProofs.Renderer.Floating.Wiring
