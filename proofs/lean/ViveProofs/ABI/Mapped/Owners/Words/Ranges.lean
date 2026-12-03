-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Words.Ranges
import ViveProofs.ABI.Mapped.Owners.Words.Frame

/-! Link the public owner's guard sequence to the parsed runtime. -/
namespace ViveProofs.ABI.Mapped.Owners.Words
open Vive.Compiler.Rendered.Owners (Image)
open Vive.C.Views (Helpers)
export ABI.Mapped.Words (ranges_if)

theorem call_ranges (l : Helpers.Linked h) (im : Image s graph name style output) :
    Vive.C.Mapped.Owners.words im.product values dst caller alloc fuel .specified .specified h =
      Vive.C.Mapped.Owners.words im.product values dst caller alloc fuel := by
  have guard_ := ranges_if (words_ := values) (dst := dst) l im.public_.shape
  simp only [Vive.C.Mapped.Owners.words,Vive.C.Mapped.Words.invoke,im.last,Option.bind_eq_bind,Option.bind,
    im.public_.parsed,guard_]

end ViveProofs.ABI.Mapped.Owners.Words
