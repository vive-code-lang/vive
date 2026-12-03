-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Publication

/-!
# Observing a private operation

Each prepared request carries its named provider and the complete
role assignment. A reply selects the source continuation with that
outcome. An explicit owner drop and a return are distinct points.
The final frame identifies the name and value of every public slot.
-/
namespace Vive.Compiler.Correspondence.Operation
open Core Marked

inductive Script (c : Client) (p : Checked) where
  | unsupported (why : String)
  | finish (end_ : Final c)
  | invoke (call : Dispatch c p) (next : Bool → Script c p)
  | item (index : UInt64) (buffer word : Atom) (next : Script c p)
  | discard (name : String) (v : Atom) (next : Script c p)

def Script.protocol : Script c p → Protocol
  | .unsupported why => .unsupported why
  | .finish result => .returns result.edge result.outputs
  | .invoke call next => .call call.callee.proc.decl.name call.args fun ok => (next ok).protocol
  | .item i buffer word next => .call (.item i) [⟨0,buffer⟩,⟨1,word⟩] fun _ => next.protocol
  | .discard _ v next => .call .release [⟨0,v⟩] fun _ => next.protocol

inductive Taken (env : Tape) : Script c p → List Exchange → Script c p → Prop where
  | here : Taken env script [] script
  | invoke (name : r.name = .procedure d.callee.proc.decl.name) (inputs : Fits env d.args r.args)
      (more : Taken env (next r.ok) calls rest) : Taken env (.invoke d next) (r :: calls) rest
  | item (operation : r.name = .item i) (buffer : r.args[0]! = buf.value env) (item : r.args[1]! = v.value env)
      (more : Taken env next calls rest) : Taken env (.item i buf v next) (r :: calls) rest
  | discard (operation : r.name = .release) (value : r.args[0]! = v.value env)
      (more : Taken env next calls rest) : Taken env (.discard name v next) (r :: calls) rest

def Script.matches (env : Tape) : Script c p → Observation → Prop
  | .finish f, .returned b slots => b = f.edge ∧ Fits env f.outputs slots
  | .invoke d _, .request name args => name = .procedure d.callee.proc.decl.name ∧ Fits env d.args args
  | .item i buf v _, .request name args => name = .item i ∧ args[0]! = buf.value env ∧ args[1]! = v.value env
  | .discard _ v _, .request name args => name = .release ∧ args[0]! = v.value env
  | _,_ => False

def Follows (env : Tape) (plan : Script c p) (trace : List Exchange) (point : Observation) :=
  ∃ rest, Taken env plan trace rest ∧ rest.matches env point

theorem Script.follows (run : Allows env point (Script.protocol plan) trace) :
    Follows env plan trace point := by
  induction plan generalizing trace with
  | unsupported => cases run
  | finish f =>
    cases run with
    | returns fit => exact ⟨_,.here,rfl,fit⟩
  | invoke d next ih =>
    cases run with
    | request fit => exact ⟨_,.here,rfl,fit⟩
    | call name fit tail =>
      obtain ⟨rest,taken,here⟩ := ih _ tail
      exact ⟨rest,.invoke name fit taken,here⟩
  | item i buf v next ih =>
    cases run with
    | request fit =>
      simp only [Fits,List.forall_mem_cons] at fit
      exact ⟨_,.here,rfl,fit.1,fit.2.1⟩
    | call name fit tail =>
      obtain ⟨rest,taken,here⟩ := ih tail
      simp only [Fits,List.forall_mem_cons] at fit
      exact ⟨rest,.item name fit.1 fit.2.1 taken,here⟩
  | discard name v next ih =>
    cases run with
    | request fit => exact ⟨_,.here,rfl,fit _ (List.mem_cons_self ..)⟩
    | call name fit tail =>
      obtain ⟨rest,taken,here⟩ := ih tail
      exact ⟨rest,.discard name (fit _ (List.mem_cons_self ..)) taken,here⟩

theorem Taken.unique (seen : Taken env script calls a) (same : Taken env script calls b) : a = b := by
  induction seen with
  | here => cases same; rfl
  | invoke _ _ _ ih => cases same; apply ih; assumption
  | item _ _ _ _ ih => cases same; apply ih; assumption
  | discard _ _ _ ih => cases same; apply ih; assumption

theorem Follows.next (done : Follows env plan trace point) (seen : Taken env plan trace rest) :
    rest.matches env point := by
  obtain ⟨_,taken,next⟩ := done
  exact taken.unique seen ▸ next

end Vive.Compiler.Correspondence.Operation
