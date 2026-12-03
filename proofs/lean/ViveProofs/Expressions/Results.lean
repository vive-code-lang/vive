-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Packages.Execution
import Vive.Compiler.Correspondence.Lexical.Results.Source

/-! Prove a result contract directly from typed source declarations.
    It applies to every successful source evaluation, whatever the
    arguments and calling policy. A deployment certificate transfers
    the property to the selected worker at its public interface. -/
namespace ViveProofs.Expressions.Results
open Vive.Core Vive.Compiler.Correspondence

open Reference
open Lexical.Results (Contract Holds)

structure Certificate (meaning : α → Lexical.Borrowed.Program) (signature : α → String → Result Lexical.Shape)
    (source : Result α) (name : String) where
  front : α
  read : source = .ok front
  proof : Contract (meaning front).find name (signature front name)

def check {meaning : α → Lexical.Borrowed.Program} {signature : α → String → Result Lexical.Shape}
    (source : Result α) (verify : ∀ f name, Result (Contract (meaning f).find name (signature f name))) :
    (name : String) → Result (Certificate meaning signature source name) :=
  match source with
  | .error why => fun _ => .error why
  | .ok front =>
    let all := verify front
    fun n => (all n).map fun ok => ⟨front,rfl,ok⟩

def shape (signature : α → String → Result Lexical.Shape) (source : Result α) (name : String) := source.bind fun s => signature s name

namespace Certificate
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {signature : α → String → Result Lexical.Shape}
variable (cert : Certificate meaning signature src name)
include cert

theorem source (run : Views.Evaluated (src.map meaning) name args policy m (some ws) out) :
    Holds (shape signature src name) ws := by
  have p : ((meaning cert.front).serial policy).produces name args m (some ws) out := by
    simpa [Views.Evaluated,cert.read,Except.map,Lexical.Borrowed.Program.evaluate_iff] using run
  have v := Contract.holds (p := (meaning cert.front).serial policy) cert.proof p
  simpa [shape,cert.read,Except.bind] using v

theorem receives (run : Views.Receives (src.map meaning) name args policy oracle m (some ws) out) :
    Holds (shape signature src name) ws := by
  let p := ((meaning cert.front).serial policy).on (.host true oracle)
  have h : p.produces name args m (some ws) out := by simpa [p,Views.Receives,cert.read,Except.map] using run
  have v := Contract.holds (p := p) cert.proof h
  simpa [shape,cert.read,Except.bind] using v

theorem compiled (c : Views.Translation meaning src built name target)
    (out : Views.CompiledEmits built target args policy m (some ws) s) : Holds (shape signature src name) ws :=
  cert.source (c.evaluate_iff.mpr out)

theorem hosted (c : Views.Translation meaning src built name target true) (valid : Lexical.HostFrame.conforms c.graph oracle)
    (out : Views.Runs built target args policy oracle m (some ws) s) : Holds (shape signature src name) ws :=
  cert.receives ((c.hosted_iff valid).mpr out)

end Certificate

def localType (src : Clients.Sources) := Lexical.Results.declared src.client.checked

abbrev Components := Certificate Components.meaning localType

def components (src : Result Clients.Sources) : (name : String) → Result (Components src name) :=
  check src fun s => Lexical.Results.components s.client s.library s.direct

def file (s : Documents) := components (Clients.standalone s)
def client (s : Clients.Text) := components s.read

theorem authored {src : Result Clients.Sources} (h : Holds (shape localType src name) value) :
    ∃ s fn d, src = .ok s ∧ Lexical.findFunction s.client.checked name = some fn ∧
      Lexical.Shape.read s.client.checked.types fn.result = .ok d ∧ d.contains value := by
  obtain ⟨_,ok,inside⟩ := h
  obtain ⟨s,read,decl⟩ := Result.bind_ok ok
  obtain ⟨fn,sh,found,check_,ok⟩ := Holds.source (m := s.client.checked) ⟨_,decl,inside⟩
  exact ⟨s,fn,sh,read,found,check_,ok⟩

def manifestType (src : Packages.Meaning) := Lexical.Results.retained src.catalog

abbrev Manifest := Certificate Packages.Meaning.program manifestType

def imported (src : Result Packages.Meaning) : (name : String) → Result (Manifest src name) :=
  check src fun s => Lexical.Results.imported s.catalog s.contracts

def manifest (t : Packages.Text) := imported t.read

theorem Manifest.compiled (cert : Manifest text.read name) (checked : Packages.Resolved text.read input name target)
    (allowed : Packages.Text.accepts text name args) (out : text.emits input name target args policy m (some v) s) :
    Holds (shape manifestType text.read name) v :=
  cert.source ((Packages.Resolved.emits_iff checked allowed).mpr out)

end ViveProofs.Expressions.Results
