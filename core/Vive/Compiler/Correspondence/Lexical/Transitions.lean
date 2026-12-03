-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Implements

/-! Reconstruct one lexical transition from facts along a target path.
    The returned evidence identifies its exit and visible bindings. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

private def value (e : Scalar) (vars : Scope Term) (f : Facts) :
    Result (Symbolic f fun v => e.eval (vars.eval v)) :=
  (e.symbolic f vars).elim (.error "unproved value on this path") .ok

def assign (fresh : Bool) (name : String) (d : Domain) (e : Scalar) (edges : Edges) :
    Reify (edges.resolve ∘ enter fresh name d e) := fun vars f => do
  match ← value (.restrict d e) vars f with
  | ⟨none,h⟩ =>
    return ⟨.answer none,fun v hv => by simp [Endpoint.eval,enter,h v hv,Edges.resolve,Edges.escape]⟩
  | ⟨some w,h⟩ =>
    let result := if fresh then (name,w)::vars else vars.assign name w
    return ⟨edges.next.accept result,fun v hv => by
      simp only [Function.comp_apply,enter,h v hv, Option.map_some,Edges.resolve,Sum.elim_inl,Destination.eval]
      cases fresh <;> simp [result,Scope.eval,Scope.assign_map]; rfl⟩

def branching (cond : Scalar) (edges : Edges) (y n : Destination) :
    Reify (edges.choose y n ∘ choice cond) := fun vars f => do
  match ← value cond vars f with
  | ⟨none,h⟩ =>
    return ⟨.answer none,fun v hv => by simp [Endpoint.eval,choice,h v hv,Edges.choose,Edges.escape]⟩
  | ⟨some w,h⟩ =>
    let some ⟨b,bit⟩ := truth? f w | throw "undetermined source predicate"
    return ⟨(if b then y else n).accept vars,fun v hv => by
      cases b <;> simp [choice,h v hv,bit v hv,Edges.choose]⟩

def returned (e : Option Scalar) (edges : Edges) :
    Reify (fun vars => edges.resolve (.inr (.answer (e.bind (Scalar.eval vars))))) := fun vars f => do
  match e with
  | none => return ⟨.answer none,fun _ _ => rfl⟩
  | some e =>
    let ⟨x,h⟩ ← value e vars f
    return ⟨.answer x,fun v hv => by simp [Endpoint.eval,h v hv,Edges.resolve,Edges.escape]⟩

def transfer (again : Bool) (edges : Edges) :
    Reify (fun vars => edges.resolve (.inr (if again then .again vars else .leave vars))) := fun vars _ =>
  .ok ⟨(if again then edges.again else edges.leave).accept vars,fun v _ => by
    cases again <;> simp [Edges.resolve,Edges.escape]⟩

private def symbolicParams (ds : Scope Domain) (args : List Term) (f : Facts) :
    Result {out : Option (Scope Term) // Fact f fun v =>
      parameters ds (args.map (Term.eval v)) = out.map (Scope.eval v)} := do
  match ds, args with
  | [], [] => return ⟨some [],fun _ _ => rfl⟩
  | (name,d)::ds, x::xs =>
    let some pass := within? f x d | throw s!"unproved input guard for '{name}'"
    match pass with
    | ⟨false,h⟩ => return ⟨none,fun v hv => by simp [parameters, h v hv]⟩
    | ⟨true,h⟩ =>
      let ⟨rest,ok⟩ ← symbolicParams ds xs f
      return ⟨rest.map ((name,x) :: ·),fun v hv => by
        simp only [List.map_cons,parameters,h v hv,↓reduceIte,ok v hv]
        cases rest <;> rfl⟩
  | _, _ => throw "argument layout differs from the procedure"

def entry (p : Procedure) (next : Destination) :
    Reify (fun vars => Edges.resolve {next} (arguments p (vars.map Prod.snd))) := fun vars f => do
  let ⟨args,h⟩ ← symbolicParams p.params (vars.map Prod.snd) f
  let dest := match args with | none => Endpoint.answer none | some ps => next.accept ps
  return ⟨dest, fun v hv => by
    have eq := h v hv
    have names : (vars.eval v).map Prod.snd = (vars.map Prod.snd).map (Term.eval v) := by
      simp [Scope.eval,Scope.mapValues,Function.comp_def]
    simp only [arguments,names,eq]
    cases args <;> simp [dest,Edges.resolve,Edges.escape]; rfl⟩

end Vive.Compiler.Correspondence.Lexical
