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
