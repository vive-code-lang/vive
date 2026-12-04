-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source
import ViveProofs.Inference.Headers.Prepared

/-! The prepared header uses the exact tokens of its
    source parameters. Solver bindings at those sites
    can thus be read from their source positions. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Persistence (signature)

def Labeled (w : Work) (sig : Signature) := sig.params.toList.map Prod.fst = w.function.params.toList.map ParamDecl.name

def Named (q : Problem) (w : Work) := Labeled w (signature q w)

theorem signature_of {w : Work} (found : q.signatures[w.decl.name.text]? = some f) : signature q w = f := by
  simp [signature,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?,found]

theorem labeled {s : Store} (h : Headers.layout s f = Headers.source env w) : Labeled w f := by
  have eq := congrArg (fun p : Headers.Plan => p.inputs.map (·.1)) h
  simpa [Labeled,Headers.layout,Headers.describe,Headers.source,Headers.sourceParameter,Function.comp_def] using eq

theorem prepared (ok : Elaboration.prepare work env ext ts = .ok checker) (unique : Headers.UniqueNames work) (mem : w ∈ work) :
    Named checker.problem w := by
  obtain ⟨_,found,layout⟩ := Headers.prepared_row ok unique mem
  unfold Named
  rw [signature_of found]
  exact labeled layout

theorem Named.after (h : Named q w) (eq : z.signatures = q.signatures) : Named z w := by
  unfold Named signature
  rw [eq]
  exact h

theorem Named.labels (h : Named q w) (found : q.signatures[w.decl.name.text]? = some f) : Labeled w f := by
  unfold Named at h
  rw [signature_of found] at h
  exact h

end ViveProofs.Inference.Bodies.Occurrences.Rows
