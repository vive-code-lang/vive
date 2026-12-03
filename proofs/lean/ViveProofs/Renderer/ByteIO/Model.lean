-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Order

/-! Unsigned C element operations after preprocessing. An address
    denotes the start of a live byte range in ordinary memory. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

export Vive.C.ByteIO (Host Width Word Copy Lane Program sample assemble)

namespace Host
export Vive.C.ByteIO.Host (mk select big bswap)
end Host
namespace Width
export Vive.C.ByteIO.Width (w16 w32 w64 bytes ofBytes?)
end Width
namespace Word
export Vive.C.ByteIO.Word (mk width big)
end Word
namespace Copy
export Vive.C.ByteIO.Copy (mk order convert load store)
end Copy
namespace Lane
export Vive.C.ByteIO.Lane (mk index shift)
end Lane
namespace Program
export Vive.C.ByteIO.Program (mk read write addresses lanes alternative)
end Program

theorem selected (h : Host.select host alt = some copy) :
    alt = some ⟨copy.width,copy.order⟩ ∧ host.big = some copy.big ∧ (copy.swapped → host.bswap) := by
  unfold Host.select at h
  obtain ⟨word,used,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨big,env,h⟩ := Option.bind_eq_some.mp h
  rcases word with ⟨width,order⟩
  cases b : host.bswap <;> cases big <;> cases order <;>
    simp [b] at h <;> cases h <;> simp [Copy.order,used,env,b]

theorem Copy.load_eq (copy : Copy) (size : bytes.length = copy.width.bytes) :
    copy.load bytes = (decode copy.order bytes).toUInt64 := by
  unfold Copy.load Copy.convert Copy.order
  cases copy.swapped <;> simp [←size,swap_decode]

theorem Copy.store_eq (copy : Copy) (value : UInt64) :
    copy.store value = encode copy.order copy.width.bytes value.toNat := by
  unfold Copy.store Copy.convert Copy.order
  cases copy.swapped <;> simp [encode_swap,encode_mod]

@[simp] theorem sample_length (bytes : Nat → UInt8) : (sample n bytes).length = n := by simp [sample]

end ViveProofs.Renderer.ByteIO

namespace Vive.C.ByteIO.Copy
export ViveProofs.Renderer.ByteIO.Copy (load_eq store_eq)
end Vive.C.ByteIO.Copy
