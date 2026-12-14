-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Words
import Vive.Core.Reference.FrameOccupancy.Ready.Scalar
import Vive.Core.Reference.FrameOccupancy.Ready.Host
import Vive.Core.Reference.FrameOccupancy.Ready.Bytes
import Vive.Core.Reference.FrameOccupancy.Ready.Destinations
import Vive.Core.Reference.FrameOccupancy.Ready.Products
import Vive.Core.Reference.FrameOccupancy.Ready.Dense
import Vive.Core.Reference.FrameOccupancy.Ready.Sparse
import Vive.Core.Reference.FrameOccupancy.Ready.Sequences

/-! Progress of individual instructions in the ordinary reference machine.
    These predicates describe the physical operands consumed by runOp and
    call preflight. The conclusion permits either actual success or refusal. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def Ready (rs : List Record) (a : Facts) : Op → Prop
  | .host op => HostOperands rs a op
  | .destination op => DestinationOperands a op
  | .scalar _ expr => ScalarInputs rs a expr
  | op => WordOperands a op ∨ ByteOperands a op ∨ ProductOperands rs a op ∨
      DenseOperands rs a op ∨ SparseOperands rs a op ∨ SequenceOperands rs a op

instance (rs a op) : Decidable (Ready rs a op) := by
  -- Specialize the constant operand cases while compiling each operation.
  letI : Decidable False := .isFalse id
  letI : Decidable True := .isTrue True.intro
  cases op <;>
    dsimp only [Ready, WordOperands, WordInputs, ByteOperands, ProductOperands, DenseOperands, SparseOperands, SequenceOperands] <;>
    infer_instance

/-- The primitive produces an ordinary result from any slots that realize
the operand facts. This concerns the Lean model of the instruction. Valid
backing for descriptors and provider effects have separate specifications. -/
theorem Matches.runs (seen : Matches rs args row slots) (ok : Ready rs row op) :
    ∃ out, runOp policy slots mem op = .ok out := by
  unfold Ready at ok
  split at ok
  · exact seen.runsHost ok
  · exact seen.runsDestination ok
  · exact seen.runsScalar ok
  rcases ok with word | byte | product | dense | sparse | sequence
  · exact seen.runsWords word
  · exact seen.runsBytes byte
  · exact seen.runsProduct product
  · exact seen.runsDense dense
  · exact seen.runsSparse sparse
  · exact seen.runsSequence sequence

/-- Windows name distinct actuals. Their positions and bounds are read
in the caller's pre-transfer frame. -/
def WindowsReady (a : Facts) (args : List Nat) (ws : List CallWindow) : Prop :=
  (ws.map (·.position)).Nodup ∧ ∀ w ∈ ws, w.position < args.length ∧
    a[args[w.position]!]!.fits .bytes ∧ WordOperand a w.start ∧ WordOperand a w.count

instance (a xs ws) : Decidable (WindowsReady a xs ws) := by
  unfold WindowsReady
  infer_instance

theorem Matches.windows (seen : Matches rs args row slots) (ok : WindowsReady row xs ws) :
    ∀ w ∈ ws, WindowInputs slots xs w := by
  intro w hit
  obtain ⟨valid, bytes, first, count⟩ := ok.2 w hit
  obtain ⟨_, b⟩ := seen.byteView bytes
  obtain ⟨_, i⟩ := seen.word first
  obtain ⟨_, n⟩ := seen.word count
  exact ⟨valid, _, _, _, b, i, n⟩

/-- If all preflight operands are readable, the machine either supplies the
callee's frame or takes the caller's refusal continuation. -/
theorem Matches.prepares (seen : Matches rs args row slots) (ok : WindowsReady row xs ws) :
    ∃ input, prepareCall slots xs ws = .ok input := by
  rcases prepare_exact ws (seen.windows ok) ok.1 with refused | ⟨_, _, prepared, _⟩
  · exact ⟨_, refused⟩
  · exact ⟨_, prepared⟩

end Vive.Core.Reference.FrameOccupancy.Composition
