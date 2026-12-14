-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transfers
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.FrameOccupancy.Sparse
import Vive.Core.Reference.FrameOccupancy.Scalar
import Vive.Core.Reference.FrameOccupancy.Growth
import Vive.Core.Reference.FrameOccupancy.Copies
import Vive.Core.Reference.FrameOccupancy.Compact
import Vive.Core.Reference.FrameOccupancy.Objects
import Vive.Core.Reference.FrameOccupancy.Variants

/-! Frame facts and asset accounting for checked primitive instructions. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check Ownership

theorem chose {x y : Option Edges} (found : (x <|> y) = some item) :
    x = some item ∨ y = some item := by
  cases x <;> simp_all

theorem unpack_size (seen : Matches records args a s)
    (known : primitive records d a (.unpack src ids) = some edges)
    (held : liveAt s src = .ok (.record vs)) : ids.length = vs.length := by
  dsimp only [primitive,family,products,aggregate,variants] at known
  split at known <;> try contradiction
  rename_i ts ty
  split at known <;> try contradiction
  have product := seen.value (shape := .product ts) (.inr ty) held
  cases product
  omega

theorem primitive_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : primitive records d a op = some edges) :
    Handled records args s mem out edges (safeOp records a op ∧ Asset.capacity.frame s ≤ mem.held) := by
  have ports : safeOp records a op ∧ Asset.capacity.frame s ≤ mem.held → Ports records a s op :=
    fun ok => checked_ports seen ok.1
  unfold primitive at known
  split at known
  · exact (simple_sound seen ran known).under (fun ok => ⟨ports ok,ok.2⟩)
  · rcases chose known with h | h
    · exact (aggregate_sound seen ran h).under ports
    · exact (variants_sound seen ran h).under And.right
  · rcases chose known with h | h
    · exact (storage_sound seen ran h).under ports
    rcases chose h with h | h
    · exact (sparse_sound seen ran h).under ports
    · exact (growth_sound seen ran h).under ports
  · exact (dense_sound seen ran known).under And.right
  · exact (compact_sound seen ran known).under And.right
  · rcases chose known with h | h
    · exact (projection_sound seen ran h).under ports
    · exact (slices_sound seen ran h).under And.right
  · exact (projection_sound seen ran known).under ports
  · exact (objects_sound seen ran known).under And.right
  · exact (host_sound seen ran known).under And.right
  · exact (copies_sound seen ran known).under And.right

end Vive.Core.Reference.FrameOccupancy.Composition
