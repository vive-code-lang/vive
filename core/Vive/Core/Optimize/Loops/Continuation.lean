-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.Arguments

namespace Vive.Core.Loops

/-- An original checked edge and the simultaneous SSA bindings at its target.
    The predecessor identifies which values were returned by a fallible call. -/
structure Continuation where
  edge : SSA.Edge
  target : Nat
  arguments : List (SSA.Value × SSA.Value)
  deriving Repr, Inhabited

def Continuation.ofEdge (p : CheckedProc) (edge : SSA.Edge) (target : Nat) : Continuation :=
  ⟨edge, target, p.graph.arguments.getD edge []⟩

/-- Read every incoming value from the same predecessor snapshot. This
    substitution works for scalars of any type and for cyclic parameters. -/
def Continuation.bind (k : Continuation) (before : SSA.Value → α) (v : SSA.Value) : α :=
  before ((k.arguments.lookup v).getD v)

theorem Continuation.bind_incoming (k : Continuation) (before : SSA.Value → α)
    (incoming : k.arguments.lookup dst = some src) : k.bind before dst = before src := by
  simp [Continuation.bind, incoming]

/-- The target frame homes for checked scalar block parameters. Other homes
    retain their current values, including owned objects and descriptors. -/
def Continuation.homeMoves (k : Continuation) : List (Nat × SSA.Value) :=
  k.arguments.filterMap fun (dst, src) => dst.home?.map (·, src)

private def install (moves : List (Nat × SSA.Value)) (before : SSA.Value → α) (frame : Array α) :=
  moves.foldr (fun (dst, src) out => out.setIfInBounds dst (before src)) frame

/-- A lowered region that holds scalars outside their original homes
    materializes them simultaneously before resuming the checked frame. -/
def Continuation.restoreHomes (k : Continuation) (before : SSA.Value → α) (frame : Array α) :=
  install k.homeMoves before frame

private theorem install_size (moves : List (Nat × SSA.Value)) :
    (install moves before frame).size = frame.size := by
  induction moves with
  | nil => rfl
  | cons pair _ ih => simpa [install] using ih

private theorem install_read (moves : List (Nat × SSA.Value)) (inside : i < frame.size) :
    (install moves before frame)[i]? =
      (moves.lookup i).elim frame[i]? (fun src => some (before src)) := by
  induction moves with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨dst, src⟩ := pair
    change ((install rest before frame).setIfInBounds dst (before src))[i]? = _
    rw [Array.getElem?_setIfInBounds, install_size]
    by_cases same : dst = i
    · subst dst
      simp [inside, List.lookup]
    · simp [same, beq_eq_false_iff_ne.mpr (Ne.symm same), ih, List.lookup]

theorem Continuation.restore_read (k : Continuation) (inside : i < frame.size) :
    (k.restoreHomes before frame)[i]? =
      (k.homeMoves.lookup i).elim frame[i]? (fun src => some (before src)) :=
  install_read _ inside

/-- The allocated word executor observes the same parallel transfer, including
    absent or cleared source values. Descriptor and ownership places stay in
    the physical frame and never occur as SSA argument destinations. -/
theorem Continuation.word_incoming (p : CheckedProc) (edge : SSA.Edge) (target : Nat)
    (before : SSA.Environment)
    (incoming : (Continuation.ofEdge p edge target).arguments.lookup dst = some src) :
    (p.graph.enter edge before)[dst]? = before.read src := by
  change (p.graph.arguments.getD edge []).lookup dst = some src at incoming
  rw [SSA.Graph.enter, SSA.assignArguments_read, incoming]
  rfl

end Vive.Core.Loops
