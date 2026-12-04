-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Values
import ViveProofs.Effects.Api.Edits.Header
import ViveProofs.Inference.Persistence.Written.Contract

/-! A resolved source header keeps the names, modes and type
    expressions in declaration order, the result expression and
    the optional grant. Resolution closes the typed signature
    using the entering nominal environment. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Environment.Declarations (erase syntaxType resolve written)
open Inference Inference.Persistence

abbrev Parameter := (String × ParamMode) × Option Ty

def parameter (p : ParamDecl) : Parameter := ((p.name.text,p.mode),p.type.map syntaxType)

structure Form where
  params : List Parameter
  result : Option Ty
  effects : Option (Array String)

def form (f : FunctionDecl) : Form :=
  ⟨f.params.toList.map parameter,f.result.map syntaxType,f.effects.map (·.map Token.text)⟩

private def input (e : TypeEnv) (p : Parameter) := p.2.map fun t => (p.1.1,
  match resolve e t,p.1.2 with | .view .bytes,.edit => Ty.view .mutableBytes | ty,_ => ty)

def ground (e : TypeEnv) (h : Form) : Option Inference.Headers.Ground := do
  let ps ← h.params.mapM (input e)
  let r ← h.result
  return ⟨ps,resolve e r⟩

private theorem original (e p) : input (erase e) (parameter p) = Written.parameter e p := by
  simp only [input,parameter,Written.parameter,Elaboration.paramType]
  cases p.type <;> simp [written]
  rfl

theorem ground_abi (e f) : ground (erase e) (form f) = Written.resolve e f := by
  have ps : (f.params.toList.map parameter).mapM (input (erase e)) = f.params.toList.mapM (Written.parameter e) := by
    induction f.params.toList with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,List.mapM_cons,List.mapM_cons,original,ih]
  unfold ground form Written.resolve
  dsimp only
  rw [ps]
  cases f.result <;> simp [written]

structure Reflects (e : TypeEnv) (spec : Form) (f : CheckedFunction) : Prop where
  signature : ground (erase e) spec = some (Persistence.contract f)
  modes_ : modes f = spec.params.map Prod.fst
  bound_ : bound f = spec.effects

theorem reflects (record : row.decl.value = .function fn) (result : Written.resolve e fn = some (Persistence.contract row)) :
    Reflects e (form fn) row := by
  refine ⟨(ground_abi e fn).trans result,?_,?_⟩
  · simp [modes,Driver.functionDecl,record,form,List.map_map,Function.comp_def,parameter]
  · simp [bound,Vive.Surface.Effects.annotation,record,form]

theorem Reflects.header (l : Reflects a spec f) (r : Reflects b spec g) (nominal : erase a = erase b)
    (same : loans a f = loans b g) : Header a b f g := by
  have signature := l.signature
  rw [nominal,r.signature] at signature
  obtain ⟨ps,result⟩ := Inference.Headers.Ground.mk.inj (Option.some.inj signature.symm)
  exact ⟨⟨Array.toList_inj.mp ps,result,l.modes_.trans r.modes_.symm,same⟩,l.bound_.trans r.bound_.symm⟩

end ViveProofs.Effects.Api.Edits
