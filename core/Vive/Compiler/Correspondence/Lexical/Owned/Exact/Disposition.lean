-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Check

/-!
# Fault unwinding with live lexical owners

Each suspended caller releases its lexical reservations after
the faulting supplier returns its memory. Public inputs and
preceding replies determine the retained values, including
outstanding duties at implicit finalizers. The certificate
checks their exact order against the live cells of the
deployed worker. It follows direct lexical paths on which a
selected target and reservation count occur at most once.
`Disposition.fault_iff` also admits a caller-supplied order
with a proof that it accounts for every release.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact

open Core Reference Marked
open FrameOccupancy.Composition (Inputs)
variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem Certificate.ordered_fault (cert : Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (valid : Disposition.Valid cert.source g cert.original.notes) :
    Disposition.Fault cert.source (replies cert.source.contracts (External g policy oracle))
      (Failed g policy oracle) (Disposition.lexical cert.source) root args m h msg final k ↔
        Provider.Execution g policy oracle (Machine.frame cert.worker args) [] m h (.fault msg) final k :=
  Disposition.certified cert.family (cert.session policy inputs supplied m h) cert.included valid

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
