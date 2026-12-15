-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Selection
import Vive.C.Exchange.Locator
import Vive.Compiler.Rendered.Survey

namespace Vive.Compiler.Optimization.Exchange
open Core Native
open C.Service (Profile)
open Optimizer.Workers (Frame)

abbrev signature := Rendered.signature

def survey : Rendered.Survey Site C.Exchange.Block :=
  ⟨"exchange",sites,C.Exchange.Parser.packet,CheckedSite,Site.check⟩

abbrev validate := survey.validate
abbrev Verified := survey.Verified
abbrev verify (l : Lowering) (root : String) (product := Rendered.Emitted.read l) := survey.verify l root product

structure Linked {l : Lowering} (out : Rendered.Emitted l) (f : Frame) (pc : Nat) (site : Site) (p : Profile) where
  block : C.Exchange.Block
  decoded : C.Exchange.readAt out.unit p (signature (l.emitter f)) (C.label pc) = some block
  checked : CheckedSite (declarations out) (l.emitter f) pc site block

theorem Verified.selected {l : Lowering} {f : Frame} {site : Site} (v : Verified l) (chosen : f ∈ l.workerFrames)
    (code : f.proc.code[pc]? = some site.instruction) (p : Profile) : Nonempty (Linked v.product f pc site p) := by
  obtain ⟨b,sel,⟨proof⟩⟩ := v.complete f chosen p (pc,site) ((inventory f.proc).mpr code)
  exact ⟨⟨b,sel,proof⟩⟩

end Vive.Compiler.Optimization.Exchange
