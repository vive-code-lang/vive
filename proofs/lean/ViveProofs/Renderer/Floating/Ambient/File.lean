-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Ambient
import ViveProofs.Renderer.Floating.Worker
import ViveProofs.Renderer.Floating.Ambient.Storage

/-!
# The ambient primitive boundary of a selected source file

Inspect every ambient declaration among the selected workers after
rendering the translation unit. For a named leaf, the certificate
gives the parsed C definition at its lowering symbol. Its physical
execution has exactly the ordinary returns specified by the source
provider oracle, including the final environment state. The statement
follows a single leaf invocation of the selected program.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.Core
open Vive.IEEE.Ambient
open Vive.Compiler.RenderedFloating.Ambient (Issued inspect)
open Native.FloatingC.Ambient (Certificate)
open Reference.Ambient (oracle)

abbrev FileCertificate (files : Vive.Source.Files) (name : String) :=
  Floating.FileCertificate files name Issued

def certifyFile (files : Vive.Source.Files) (root : String) : Result (FileCertificate files root) :=
  certifyFileWith inspect files root

theorem file_leaf (c : FileCertificate files root) (env : Environment σ)
    (selected : c.translation.selected.graph.findProc? name = some q)
    (ambient : q.decl.nativeLeaf = some (.ambient operation)) :
    ∃ b : Certificate c.translation.selected.graph c.issued.unit.definitions name (c.lowering.toModule.symbol name),
      b.proc = q ∧ b.op = operation ∧
      ∀ args store xs mem before ok next after, Ready b.adapter.operation args store xs →
        (b.adapter.Run env store before ok next after ↔ ∃ out,
        oracle env (.ambient operation) args mem before out after ∧ out.ok = ok ∧
          resumed b.adapter.operation store out = next) := by
  obtain ⟨b⟩ := c.issued.covers selected ambient
  have eq := Option.some.inj (b.selected.symm.trans selected)
  cases eq
  have op := NativeLeaf.ambient.inj (Option.some.inj (b.declared.symm.trans ambient))
  cases op
  exact ⟨b,rfl,rfl,fun _ _ _ mem _ _ _ _ ready => run_iff b env mem ready⟩

end ViveProofs.Renderer.Floating.Ambient
