-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Matching

/-! Validate a collection of labelled segments. Re-entry rebinds only
    the words read by the destination. Each segment makes positive
    progress in the selected worker, including on a backedge. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)

namespace Labels

def place (sites : Fin n → Position) (c : Cursor n) := (Destination.of (sites c.1)).accept c.2

def reached (sites : Fin n → Position) : Next n → Endpoint := Sum.elim (place sites) Endpoint.answer

private def predict (expr : Scalar) (sites : Fin n → Position) : Reify (segment n expr) (reached sites) :=
  Reify.on (expr.value ·) (fun facts vars rs => expr.symbolicValue facts vars rs)
    (f := fun _ => route n) (fun _ => rfl) fun _ _ w => do
      match w with
      | none | some [] => return ⟨.answer none,fun _ _ => rfl⟩
      | some (.lit k::rest) =>
        if ret : k = 0 then
          return ⟨.answer (some rest),fun _ _ => by
            simp [reached,route,publish,Endpoint.eval,ret,Term.eval,Terms.eval,optional]⟩
        else
          match dst : target n k with
          | none => throw "unknown continuation label"
          | some i =>
            return ⟨.active (sites i) (scope rest),fun _ _ => by
              simp [scope,place,reached,route,Endpoint.eval,ret,dst,Term.eval,Terms.eval,optional,Scope.eval,Scope.mapValues]⟩
      | _ => throw "undetermined continuation label"

def validate (w : Worker) (knowledge : Knowledge w.proc) (pos : Position)
    (first : Scalar) (steps : Array Scalar) (sites : Fin steps.size → Position) (edges : Edges) :
    Result (PLift (Implements w (Destination.of pos).accept (run first steps) edges.resolve)) := do
  let ends := List.ofFn (Destination.of ∘ sites)
  let post := reached sites
  let start ← check w knowledge pos ends _ post (predict first sites)
  let pass_ ← tabulate (α := fun i => PLift (Implements w (Destination.of (sites i)).accept
    (Computation.action (segment _ steps[i])) post 1)) fun i =>
    (check w knowledge (sites i) ends _ post (predict steps[i] sites) 1).mapError fun why =>
      s!"label {i.val+1}: {why}"
  return ⟨by
    have all : Implements w (place sites) (pass steps) (Sum.elim (place sites) Endpoint.answer) 1 :=
      Implements.indexed (fun i => (pass_ i).down)
    have finish : Implements w Endpoint.answer (.pure (fun v => Sum.inr (Signal.answer v))) edges.resolve := Implements.pure (fun _ => rfl)
    exact (start.down.seq (all.loop.cases (Implements.pure (f := id) (fun _ => rfl)))).seq finish⟩

end Labels

end Vive.Compiler.Correspondence.Lexical
