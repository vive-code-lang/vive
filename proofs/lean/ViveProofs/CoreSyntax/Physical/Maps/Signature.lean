-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Publication

/-! The map worker’s ABI depends on the presence of a separate
    destination and on the captured context. Both exits return all
    inputs; only success also publishes the fresh result. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (Ty MapSpec Proc)

def inputs (s : MapSpec) : List (String × Ty) :=
  (if s.separateOutput.isSome then [("src",.bytes),("dst",.mutbytes)] else [("plane",.mutbytes)]) ++
    s.capture.toList.map (fun c => ("context",c.ty))

def Signature (s : MapSpec) (p : Proc) :=
  p.params = [] ∧ p.byteMap = some s ∧ p.spawn? = s.spawn? ∧
    p.args.map (fun x => (x.name,x.ty,x.live)) = (inputs s).map (fun x => (x.1,x.2,true)) ++ [("out",Ty.word,false)] ∧
    p.yes = (inputs s).map Prod.fst ++ ["out"] ∧ p.no = (inputs s).map Prod.fst

theorem signature (s : MapSpec) : Signature s (s.declaration name path loc hidden) := by
  unfold MapSpec.declaration MapSpec.procedure
  cases dst : s.separateOutput <;> cases arg : s.capture <;>
    simp [Id.run,pure,Signature,inputs,MapSpec.inPlace,dst,arg]

theorem Published.formals (h : Published file ln hidden label args ps) :
    ∃ hd s p, HeaderForm args hd ∧ Resolved hd hidden s ∧ p ∈ ps ∧ Signature (issued s ln) p := by
  obtain ⟨hd,s,source,resolved,mem⟩ := h
  exact ⟨hd,s,_,source,resolved,mem,signature (name := hd.name) (path := file) (loc := ln.location) (hidden := hidden) (issued s ln)⟩

end ViveProofs.CoreSyntax.Physical.Maps
