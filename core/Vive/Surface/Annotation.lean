-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Surface.Annotation.Statements

namespace Vive.Surface.Annotation
open Elaboration

/-- Ground signatures must agree with the inferred parameters, the result
    and every explicit type in the resolved header. -/
def Header (env : TypeEnv) (f : CheckedFunction) (decl : FunctionDecl) (sig : FunctionType) : Prop :=
  sig.result = f.result ∧ sig.params = f.params ∧ decl.typeParameters.isEmpty ∧
  sig.modes.map (·.spelling) = decl.params.map (·.mode.spelling) ∧
  decl.params.map (fun p => (p.name.text,f.bindings[p.name.toSite.key]?)) =
    f.params.map (fun p => (p.1,some p.2)) ∧
  Analysis.Zipped.allArray decl.params f.params (fun p (_,ty) =>
    (p.type.map (paramType env · p.mode)).getD ty == ty) ∧
  (decl.result.map env.resolve).getD f.result = f.result

instance : Decidable (Header env f d s) := by unfold Header; infer_instance

def Ground (env : TypeEnv) (f : CheckedFunction) (sig : FunctionType) : Prop :=
  match f.templateOrigin with
  | some o => Instantiates env o sig
  | none => True

instance : Decidable (Ground env f s) := by unfold Ground; split <;> infer_instance

def WellTyped (types : TypeEnv) (templates : Instances) (fn : CheckedFunction) : Prop :=
  ∃ decl sig stmts, fn.decl.value = .function decl ∧ decl.body = .statements stmts ∧
    types.signatures[fn.decl.name.text]? = some sig ∧ Header types fn decl sig ∧ Ground types fn sig ∧
      Block ⟨types,templates,fn⟩ (Locals.formals decl fn) stmts.toList

structure Certificate (types : TypeEnv) (templates : Instances) (fn : CheckedFunction) : Type where
  body : WellTyped types templates fn

def certify (types : TypeEnv) (templates : Instances) (fn : CheckedFunction) :
    Except Failure (Certificate types templates fn) := do
  let site := fn.decl.name.toSite
  match definition : fn.decl.value with
  | .function f =>
    match body : f.body with
    | .statements stmts =>
      match found : types.signatures[fn.decl.name.text]? with
      | none => throw ⟨site,"no closed signature for the declaration"⟩
      | some sig =>
        let header ← require site "inferred types differ from the signature" (Header types fn f sig)
        let ground ← require site "instance differs from its authored signature" (Ground types fn sig)
        let typing ← block ⟨types,templates,fn⟩ (Locals.formals f fn) stmts.toList
        return ⟨⟨f,sig,stmts,definition,body,found,header.down,ground.down,typing.down⟩⟩
    | _ => throw ⟨site,"requires a Surface value body"⟩
  | _ => throw ⟨site,"requires a function declaration"⟩

end Vive.Surface.Annotation
