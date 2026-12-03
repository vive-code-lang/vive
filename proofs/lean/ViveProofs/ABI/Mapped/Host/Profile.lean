-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Host.Runtime
import Vive.Compiler.Rendered.Host.Profile

/-! Evaluate the preprocessor settings on the original issued C.
    Both profiles implement the public host runner, including the
    versioned body selected at runtime following a successful guard. -/
namespace ViveProofs.ABI.Mapped.Host.Profile
open Vive.Core Reference
open Vive.C.Mapped (Heap Kind)
open Vive.C.Mapped.Body (Space)
open Vive.C.Scalar (Store TupleResult Helpers)
open Vive.C.Preprocessor (Settings Defines)
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Views.Profile (active)
open Vive.Compiler.Rendered.Host.Profile (Side Both)
variable {input : Checked} {name : String} {req : Request} {issued : Result Vive.C.Export} {defs : Defines}

def run (issued : Result Vive.C.Export) (cfg : Settings) (defs : Defines) (args : List Kind)
    (profile : Vive.C.Scalar.Header.Profile) (bits : Vive.C.Scalar.Header.Counters.Profile)
    (header : String) (hints : Helpers) (heap : Heap) (space : Space) (caller : Store) (fuel : Nat) : Option TupleResult := do
  let product ← active cfg defs (← issued.toOption)
  execute product args profile bits header hints heap space caller fuel

variable (cfg : Settings) (side : Side input name req issued (Vive.C.Preprocessor.Speed.enabled defs))

abbrev body : Export input name req (Vive.Compiler.Rendered.Views.Profile.output
    (some (Vive.C.Preprocessor.Speed.enabled defs)) issued) := side.artifact

theorem selected : ∃ raw, issued = .ok raw ∧ active cfg defs raw = some side.artifact.product := by
  rw [Vive.Compiler.Rendered.Views.Profile.linked]
  exact Vive.Compiler.Rendered.Views.Profile.origin side.artifact.emitted

theorem run_eq :
    run issued cfg defs (body side).image.args profile bits header hints heap space caller fuel =
      linked side.artifact profile bits header hints heap space caller fuel := by
  obtain ⟨raw,ok,choose⟩ := selected cfg side
  have out : issued.toOption = some raw := by rw [ok]; rfl
  simp [run,out,choose,linked,body]

theorem answers_iff (rt : Runtime profile bits header) (hints : Helpers)
    (sized : (body side).loans.Sized heap) (ok : (body side).loans.Admitted heap)
    (objects : ¬(body side).byValue → Tuple.Writable ((body side).wrapper.destinations heap) caller (body side).image.count)
    (repr_ : initial side.certificate.head space heap xs) :
    Reports input name xs policy reply ↔ ∃ fuel result,
      run issued cfg defs (body side).image.args profile bits header hints heap space caller fuel = some result ∧
      Tuple.Reply (body side).byValue (body side).image.count ((body side).wrapper.destinations heap) caller result reply := by
  simp only [run_eq cfg side]
  exact linked_answers_iff rt hints sized ok objects side.certificate repr_

structure File (files : Vive.Source.Files) (name : String) (req : Request) where
  input : Checked
  built : Vive.Compiler.fromFiles files = .ok input
  profiles : Both input name req (req.emit input name)

def verifyFiles (files : Vive.Source.Files) (name : String) (req : Request := {symbol := "vive_entry"}) :
    Result (File files name req) := do
  let ⟨p,built⟩ ← ABI.Inputs.get (Vive.Compiler.fromFiles files)
  return ⟨p,built,← Vive.Compiler.Rendered.Host.Profile.read p name req (req.emit p name)⟩

end ViveProofs.ABI.Mapped.Host.Profile
