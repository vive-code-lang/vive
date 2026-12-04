-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Interface

/-! The visible fields of a callable. Its identity uses the
    names in its effect annotation and the declared access modes.
    All positions and checked body information may vary. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

def loans (env : TypeEnv) (row : CheckedFunction) := env.residentInputs.getD row.decl.name.text #[]

def modes (row : CheckedFunction) := (Driver.functionDecl row).toList.flatMap fun fn =>
  fn.params.toList.map fun p => (p.name.text,p.mode)

def bound (row : CheckedFunction) := (Vive.Surface.Effects.annotation row).map (·.map Token.text)

structure Signature (a b : TypeEnv) (f g : CheckedFunction) : Prop where
  params : f.params = g.params
  result : f.result = g.result
  access : modes f = modes g
  parents : loans a f = loans b g

structure Header (a b : TypeEnv) (f g : CheckedFunction) : Prop extends Signature a b f g where
  grant : bound f = bound g

private def accessDoc (ps : List (String × ParamMode)) := Driver.json <| ps.filterMap fun (name,mode) =>
  if mode == .value then none else some (name,Lean.toJson mode.spelling)

private theorem access_doc (f) : Driver.access f = accessDoc (modes f) := by
  unfold Driver.access accessDoc modes
  cases Driver.functionDecl f <;> simp [List.filterMap_map,Function.comp_def]

private def entries (xs : Option (Array String)) := xs.toList.map fun v => ("effects",Lean.toJson v)

private theorem grants (f) :
    (Vive.Surface.Effects.annotation f).toList.map (fun e => ("effects",Lean.toJson (e.map Token.text))) = entries (bound f) := by
  unfold entries bound
  cases Vive.Surface.Effects.annotation f <;> rfl

theorem Header.origins (h : Header a b f g) : Driver.originFields a f = Driver.originFields b g := by
  have reads := h.parents
  unfold loans at reads
  unfold Driver.originFields
  rw [h.params,reads]

theorem Header.signature (h : Header a b f g) : Driver.apiSignature a f = Driver.apiSignature b g := by
  unfold Driver.apiSignature Driver.parameters
  rw [grants,grants,h.params,h.result,h.origins,h.grant]

theorem Header.labels (h : Header a b f g) : Driver.access f = Driver.access g := by rw [access_doc,access_doc,h.access]

end ViveProofs.Effects.Api.Edits
