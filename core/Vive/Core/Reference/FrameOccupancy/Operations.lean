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

theorem transfers_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : transfers records a typed op = some edges) :
    Handled records args s mem out edges := by
  rcases chose known with h | h
  · exact dense_sound seen ran h
  rcases chose h with h | h
  · exact slices_sound seen ran h
  rcases chose h with h | h
  · exact copies_sound seen ran h
  rcases chose h with h | h
  · exact variants_sound seen ran h
  rcases chose h with h | h
  · exact compact_sound seen ran h
  rcases chose h with h | h
  · exact host_sound seen ran h
  · exact objects_sound seen ran h

theorem unpack_size (seen : Matches records args a s)
    (known : primitive records d a (.unpack src ids) = some edges)
    (held : liveAt s src = .ok (.record vs)) : ids.length = vs.length := by
  dsimp only [primitive,aggregate] at known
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
  rcases chose known with h | h
  · exact (simple_sound seen ran h).under (fun ok => ⟨ports ok,ok.2⟩)
  rcases chose h with h | h
  · exact (projection_sound seen ran h).under ports
  rcases chose h with h | h
  · exact (aggregate_sound seen ran h).under ports
  rcases chose h with h | h
  · exact (storage_sound seen ran h).under ports
  rcases chose h with h | h
  · exact (sparse_sound seen ran h).under ports
  rcases chose h with h | h
  · exact (growth_sound seen ran h).under ports
  · exact (transfers_sound seen ran h).under And.right

end Vive.Core.Reference.FrameOccupancy.Composition
