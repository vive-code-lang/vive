-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.File
import ViveProofs.Renderer.Floating.Ambient.Leaves.Execution

/-! Bind each ambient leaf in the selected source program to its
    emitted handler and the handler's source execution theorem. -/
namespace ViveProofs.Renderer.Floating.Ambient.Leaves
open Vive.C.Floating.Ambient (Handler)
open Vive.Core.Reference.Ambient (serve)
open Vive.Core.Native.FloatingC.Ambient (Leaf)
open Vive.IEEE.Ambient.Formula (Host)

abbrev Issued := Vive.Compiler.RenderedFloating.Ambient.IssuedWith Leaf
abbrev FileCertificate (files : Vive.Source.Files) (root : String) := Floating.FileCertificate files root Issued

def certifyFile (files : Vive.Source.Files) (root : String) : Vive.Core.Result (FileCertificate files root) :=
  certifyFileWith Vive.Compiler.RenderedFloating.Ambient.inspectLeaves files root

theorem file_iff (c : FileCertificate files root) (host : Host σ)
    (selected : c.translation.selected.graph.findProc? name = some q)
    (declared : q.decl.nativeLeaf = some (.ambient op)) :
    ∃ h : Handler, Vive.C.Floating.Ambient.resolve c.issued.unit.definitions (c.lowering.toModule.symbol name) = some h ∧
      Vive.Core.Native.FloatingC.Ambient.FrameShape q.decl h.inputs h.outputs ∧
      ∀ args store xs mem start ok next stop, Ready h args store xs →
        (h.Run host store start ok next stop ↔ ∃ out, serve host (.ambient op) args mem start out stop ∧
          out.ok = ok ∧ resumed h store out = next) := by
  obtain ⟨leaf⟩ := c.issued.covers selected declared
  cases Option.some.inj (leaf.selected.symm.trans selected)
  cases Vive.Core.NativeLeaf.ambient.inj (Option.some.inj (leaf.declared.symm.trans declared))
  exact ⟨leaf.handler, leaf.resolved, leaf.shape, fun _ _ _ mem _ _ _ _ ready => run_iff leaf host mem ready⟩

end ViveProofs.Renderer.Floating.Ambient.Leaves
