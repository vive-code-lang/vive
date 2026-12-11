-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Service.Product
import Vive.Compiler.Service.Wrapper.Shape
import Vive.Compiler.Service.Worker.Status
import Vive.C.Service.Body.Parser
import Vive.Compiler.Service.Worker.Stationary

/-!
# Comparing a service with its complete parsed C execution

Each case contains one actual result of the linked program and of
the parsed worker on the same launch. Require both executions to
be defined, including the distinction between a pending state and
a completed public response.
-/
namespace Vive.Compiler.Service.Worker
open Core
open Launch (Profiles)
open C.Service.Body (Driver Definitions)
open Runtime.Service (RunOptions)
variable {c : Product p trusted opts}

abbrev Engine (α : Type) := Definitions → Driver α

/-- The observable interface and code of one preprocessed target.
A certificate can be reused whenever two targets yield the same model. -/
structure Backend where
  observe : Bool
  defs : Definitions
  deriving DecidableEq

def backend (u : C.TranslationUnit) : Backend := ⟨true,C.Service.Body.Parser.translation u⟩

def actual (e : Engine α) (u : C.TranslationUnit) := e (C.Service.Body.Parser.translation u)

private def pair (g : Checked) (d : Driver α) (w : C.Service.Wrapper) (mode : Bool) (cfg : RunOptions) :=
  (source g cfg mode,target d w cfg fuel)

def profiles (answers : Responses g) {d : Driver α} (stationary : StationaryReader d) (w : C.Service.Wrapper) (mode := true) : Profiles {} (pair g d w mode) [] :=
  answers.cases mode {} (fun s x _ left =>
    choices stationary w.input fuel s fun t state sub right =>
      Profiles.single t (x,publish w d state) (fun cfg h => Prod.ext (left cfg (sub cfg h)) (congrArg (publish w d) (right cfg h)))) []

def Equal (row : Answer × Answer) := ∃ out, row.1 = .ok out ∧ row.2 = .ok out

private def each (row : Launch.Sample (Answer × Answer)) : Result (PLift (Equal row.2)) := do
  let (cfg,ref,native) := row
  match ref,native with
  | .error why,_ | _,.error why => throw why
  | .ok x,.ok y =>
    if ok : x = y then return ⟨⟨x,rfl,congrArg Except.ok ok.symm⟩⟩
    let flags := String.intercalate " " ("--observe" :: Launch.arguments cfg)
    throw s!"different service observations at {flags}: {reprStr x} / {reprStr y}"

structure Certificate (c : Product p trusted opts) (e : Engine α) (model : Backend := backend c.unit)
    extends Wrapper.Image c.unit c.workers model.observe where
  launches : Profiles {} (pair c.graph (e model.defs) body model.observe) []
  agrees : ∀ cfg, Equal (pair c.graph (e model.defs) body model.observe cfg)

def compare (c : Product p trusted opts) (engine : Engine α) (model : Backend)
    (image : Wrapper.Image c.unit c.workers model.observe) (answers : Responses c.graph)
    (stationary : StationaryReader (engine model.defs)) : Result (Certificate c engine model) := do
  unless (C.Service.Body.find? model.defs image.body.call.symbol).isSome do throw "the emitted service entry is outside the C worker grammar"
  let rows := profiles answers stationary image.body model.observe
  let ok ← Certification.all (P := fun x => Equal x.2) each rows.values
  return ⟨image,rows,fun cfg => by
    obtain ⟨x,mem,eq⟩ := rows.complete cfg
    exact eq.symm ▸ ok.down x mem⟩

def stock (c : Product p trusted opts) (model : Backend := backend c.unit) :
    Result (Certificate c C.Service.Body.Scheduling.stock model) := do
  let image ← Wrapper.read c.unit c.workers model.observe
  compare c C.Service.Body.Scheduling.stock model image (responses c.graph) (sessionStationary (ticks := id) (how := true) (g := .label))

end Vive.Compiler.Service.Worker
