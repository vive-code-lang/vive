-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Primitives
import ViveProofs.Renderer.Floating.Header.Binding

/-!
# VC-007 · C worker execution with parsed IEEE runtime helpers

A serialized word is reconstructed exactly after a full byte copy
in either byte order. The cast validity check establishes that the
source and destination have the same width and that a declared copy
covers each byte. Both the memcpy and builtin forms preserve every
encoding, including sign bits, subnormals and NaN payloads.

The source profile selects the helper definitions from the supplied
header. Each arithmetic request, with its input and output bitcasts,
then uses a concrete numerical primitive. `linked_refinement` assumes
the IEEE result contract for just the resolved primitives in the C
definition and proves an entire permitted Core execution with the
same live slots. The bit model assumes a common byte order, IEEE
representation and eight-bit bytes. External includes, host
arithmetic, the compiler and ABI are supplied by the build.
-/

namespace ViveProofs.Renderer.Floating

namespace Header

open Vive.Core
open Native.FloatingC (Issued Link)
open Arithmetic.Floating (Completion)

/-- Execution with the helper implementations read from the header
    produces a permitted Core result. The target obligations are
    the numerical primitives in the worker after resolving aliases. -/
theorem linked_refinement (cert : Issued p l name) (link : Link cert profile text) (order : Bool)
    (host : Required link.header.library cert.image.definition.worker platform) (inputs : Arguments cert args) :
    ∃ ok out, Returns cert (link.header.library.link order platform) args ok out ∧
      Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state :=
  issued_required cert (required_link link.header.valid order host) inputs

theorem linked_reference (cert : Issued p l name) (link : Link cert profile text) (order : Bool)
    (inputs : Arguments cert args) :
    ∃ ok out, Returns cert (link.header.library.link order canonical) args ok out ∧
      ∀ extra, Reference.Machine.exec p policy (extra + cert.image.source.actions.length + 1)
        (Reference.Machine.frame cert.image.proc args) [] mem = .ok (.returned ok out, mem) := by
  rw [linked_canonical link.header.valid]
  exact issued_canonical cert inputs

end Header

end ViveProofs.Renderer.Floating
