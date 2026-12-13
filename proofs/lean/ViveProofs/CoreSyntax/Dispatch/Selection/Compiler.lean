-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Origin
import ViveProofs.CoreSyntax.Dispatch.Selection.Return
import Vive.Compiler.Check

/-! Pair the actual compiler result with the indexed-call coverage
    of the supplied sources. The certificate contains a concrete
    checked route for every visible indexed row in every input file. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core

def Compiled (build : Result Checked) (sources : List (String × String)) (graph : Checked) :=
  build = .ok graph ∧ ∀ src ∈ sources, Complete graph src.1 src.2

private def allSites (p : Checked) (inputs : List (String × String)) := inputs.all fun src => covers p src.1 src.2

private theorem allSites_iff : allSites p inputs ↔ ∀ src ∈ inputs, Complete p src.1 src.2 := by
  simp only [allSites,List.all_eq_true,covers_iff]

def verify (build : Result Checked) (sources : List (String × String)) : Result {graph // Compiled build sources graph} :=
  match build with
  | .error e => .error e
  | .ok p =>
    if h : allSites p sources then .ok ⟨p,rfl,allSites_iff.mp h⟩
    else .error "indexed calls differ between the physical input and the checked graph"

theorem verify_iff : (verify build sources).isOk ↔ ∃ p, Compiled build sources p := by
  simp only [Compiled,←allSites_iff]
  cases build with
  | error _ => simp [verify,Compiled,Except.isOk,Except.toBool]
  | ok p =>
    by_cases h : allSites p sources <;> simp [verify,Compiled,←allSites_iff,h,Except.isOk,Except.toBool]

def fromSource (text : String) :=
  verify (Vive.Compiler.fromSource text) [("",(Vive.Source.Comments.inspect text).render text)]

theorem fromSource_iff : (fromSource text).isOk ↔ ∃ p, Vive.Compiler.fromSource text = .ok p ∧
    Complete p "" ((Vive.Source.Comments.inspect text).render text) := by
  rw [fromSource,verify_iff]; simp [Compiled]

def fromFiles (files : Vive.Source.Files) := verify (Vive.Compiler.fromFiles files) files.texts

theorem fromFiles_iff :
    (fromFiles files).isOk ↔ ∃ p, Vive.Compiler.fromFiles files = .ok p ∧ ∀ s ∈ files.texts, Complete p s.1 s.2 :=
  verify_iff

theorem At.known {i : Nat} (at_ : At p q loc d f pc first) (hit : d.targets[i]? = some name) :
    ∃ w, Reference.Machine.findProc p name = .ok w ∧ w.decl.args.length = f.args.length := by
  obtain ⟨w,res,arity⟩ := at_.workers name (List.mem_of_getElem? hit)
  exact ⟨w,by simp only [Reference.Machine.findProc,res],arity⟩

end ViveProofs.CoreSyntax.Dispatch.Selection
