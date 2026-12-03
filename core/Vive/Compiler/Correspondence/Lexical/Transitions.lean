-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Prediction

/-! Reconstruct one lexical transition from facts along a target path.
    The returned evidence identifies its exit and visible bindings. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

def assign (fresh : Bool) (name : String) (d : Shape) (e : Scalar) (edges : Edges) :
    Reify (enter fresh name d e) edges.resolve :=
  Reify.value (.restrict d e) (f := save fresh name) (fun _ => rfl) fun vars _ w =>
    .ok ⟨edges.resolve (save fresh name vars w),fun v _ => by
      cases w with
      | none => rfl
      | some w =>
        simp only [save,optional,Option.map_some,Edges.resolve,Sum.elim_inl,Destination.eval]
        cases fresh <;> simp [Scope.eval,Scope.assign_map]; rfl⟩

def discard (e : Scalar) (edges : Edges) : Reify (executeEffect e) edges.resolve :=
  Reify.value e (f := discarded) (fun _ => rfl) fun vars _ w =>
    .ok ⟨edges.resolve (discarded vars w),fun v _ => by
      cases w <;> simp [discarded,optional,Edges.resolve,Edges.escape]; rfl⟩

def branching (cond : Scalar) (edges : Edges) (y n : Destination) :
    Reify (choice cond) (edges.choose y n) :=
  Reify.scalar cond (f := decideBranch) (fun _ => rfl) fun vars f w => do
    match w with
    | none => return ⟨.answer none,fun _ _ => rfl⟩
    | some w =>
      let some ⟨b,bit⟩ := truth? f w | throw "undetermined source predicate"
      return ⟨(if b then y else n).accept vars,fun v hv => by
        cases b <;> simp [decideBranch,optional,bit v hv,Edges.choose]⟩

def returned (e : Option Scalar) (edges : Edges) : Reify (returnValue e) edges.resolve :=
  match e with
  | none => Reify.ofPure (f := fun _ => Sum.inr (Signal.answer none)) (fun _ _ => .ok ⟨.answer none,fun _ _ => rfl⟩)
  | some e => Reify.value e (f := fun _ v => Sum.inr (Signal.answer v)) (fun _ => rfl) (fun _ _ v =>
      .ok ⟨.answer v,fun _ _ => rfl⟩)

def transfer (again : Bool) (edges : Edges) :
    ReifyPure (fun vars => edges.resolve (.inr (if again then .again vars else .leave vars))) := fun vars _ =>
  .ok ⟨(if again then edges.again else edges.leave).accept vars,fun v _ => by
    cases again <;> simp [Edges.resolve,Edges.escape]⟩

private def symbolicParams (ds : Named Shape) (args : List Term) (f : Facts) :
    Result {out : Option (Scope Terms) // Fact f fun v =>
      parameters ds (args.map (Term.eval v)) = out.map (Scope.eval v)} := do
  match ds, args with
  | [], [] => return ⟨some [],fun _ _ => rfl⟩
  | (name,d)::ds, ws =>
    let x : Terms := ws.take d.width
    let xs := ws.drop d.width
    let some pass := d.admits? f x | throw s!"unproved input guard for '{name}'"
    match pass with
    | ⟨false,h⟩ => return ⟨none,fun v hv => by simp [parameters,←List.map_take,show ¬d.contains _ from mt (h v hv).mp Bool.false_ne_true,x]⟩
    | ⟨true,h⟩ =>
      let ⟨rest,ok⟩ ← symbolicParams ds xs f
      return ⟨rest.map ((.named name,x) :: ·),fun v hv => by
        have bound := (h v hv).mpr rfl
        dsimp only [x,Terms.eval] at bound
        simp only [parameters,←List.map_take,←List.map_drop,bound,↓reduceIte]
        rw [show parameters _ _ = _ from ok v hv]
        cases rest <;> rfl⟩
  | _, _ => throw "argument layout differs from the procedure"

def entry (p : Procedure) (next : Destination) :
    ReifyPure (fun vars => Edges.resolve {next} (arguments p (vars.flatMap Prod.snd))) := fun vars f => do
  let ⟨args,h⟩ ← symbolicParams p.params (vars.flatMap Prod.snd) f
  let dest := match args with | none => Endpoint.answer none | some ps => next.accept ps
  return ⟨dest, fun v hv => by
    have eq := h v hv
    have names : (vars.eval v).flatMap Prod.snd = (vars.flatMap Prod.snd).map (Term.eval v) := by
      simp [Scope.eval,Scope.mapValues,List.flatMap_map,List.map_flatMap,Function.comp_def]
    simp only [arguments,names,eq]
    cases args <;> simp [dest,Edges.resolve,Edges.escape]; rfl⟩

end Vive.Compiler.Correspondence.Lexical
