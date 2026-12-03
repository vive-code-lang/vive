-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Status
import Vive.C.Service.Body.Parser
import Vive.C.Service.Body.Scheduling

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

def actual (e : Engine α) (u : C.TranslationUnit) := e (C.Service.Body.Parser.unit u.definitions)

private def pair (g : Checked) (d : Driver α) (w : C.Service.Wrapper) (cfg : RunOptions) :=
  (source g cfg,target d w cfg fuel)

def profiles (g : Checked) (d : Driver α) (w : C.Service.Wrapper) : Profiles {} (pair g d w) [] :=
  cases g {} (fun s x _ left =>
    choices d w.input fuel s fun t state sub right =>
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

structure Certificate (c : Product p trusted opts) (e : Engine α) extends Wrapper.Image c.unit c.workers true where
  launches : Profiles {} (pair c.graph (actual e c.unit) body) []
  agrees : ∀ cfg, Equal (pair c.graph (actual e c.unit) body cfg)

def read (c : Product p trusted opts) (engine : Engine α) : Result (Certificate c engine) := do
  let image ← Wrapper.read c.unit c.workers true
  let defs := C.Service.Body.Parser.unit c.unit.definitions
  unless (C.Service.Body.find? defs image.body.call.symbol).isSome do throw "the emitted service entry is outside the C worker grammar"
  let rows := profiles c.graph (engine defs) image.body
  let ok ← Reference.Ownership.Arena.each (P := fun x => Equal x.2) each rows.values
  return ⟨image,rows,fun cfg => by
    obtain ⟨x,mem,eq⟩ := rows.complete cfg
    exact eq.symm ▸ ok.down x mem⟩

def stock (c : Product p trusted opts) := read c C.Service.Body.Scheduling.stock

end Vive.Compiler.Service.Worker
