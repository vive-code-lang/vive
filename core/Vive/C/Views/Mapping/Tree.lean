-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Fixed
import Vive.C.Views.Worker.Route

/-! A closed finite kernel may call a second kernel. The resolved
    callee, parameter routes and both continuations belong to
    the original parsed C worker. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)

structure Target where
  callee : Callable
  routes : List Call.Route
  plain : callee.forward = none
  direct : ∀ r ∈ routes, r.window = none

def Target.worker (k : Target) := k.callee.worker

def Target.load (k : Target) (vars : Vars) (s : Slots) := do
  let args ← Call.gather vars s #[] k.routes
  return (initial k.worker args #[]).slots

def Target.restore (k : Target) (s child : Slots) := Call.restore s child k.routes

inductive Tree where
  | ret (ok : Bool)
  | jump (next : Tree)
  | assign (dst : Place) (e : Expr) (next : Tree)
  | branch (e : Expr) (yes no : Tree)
  | fixed (v : Fixed.Script) (next : Tree)
  | guard_ (v : Guarded) (yes no : Tree)
  | call (target : Target) (body yes no : Tree)

inductive Fits (find : Program.Resolver) : Worker → String → Tree → Prop where
  | ret (fetch : w.fetch l = some (.ret ok)) : Fits find w l (.ret ok)
  | jump (fetch : w.fetch l = some (.jump k)) (tail : Fits find w k next) : Fits find w l (.jump next)
  | assign (fetch : w.fetch l = some (.assign p e k)) (tail : Fits find w k next) : Fits find w l (.assign p e next)
  | branch (fetch : w.fetch l = some (.branch e y n)) (left : Fits find w y a) (right : Fits find w n b) : Fits find w l (.branch e a b)
  | fixed (matched : Fixed.Matches w l d exit) (next : Fits find w exit a) : Fits find w l (.fixed d a)
  | guard_ (fetch : w.fetch l = some (.calculation (.guarded g))) (yes : Fits find w g.finish a) (no : Fits find w g.refusal b) :
      Fits find w l (.guard_ g a b)
  | call {k : Target} (fetch : w.fetch l = some (.call site)) (plain : site.preflight = none)
      (resolved : find site.symbol = some k.callee) (args : site.routes w.vars k.worker.params = some k.routes)
      (body : Fits find k.worker k.worker.entry child) (yes : Fits find w site.yes a) (no : Fits find w site.no b) :
      Fits find w l (.call k child a b)

structure Kernel (find : Program.Resolver) where
  callee : Callable
  code : Tree
  plain : callee.forward = none
  route : Fits find callee.worker callee.worker.entry code

structure Port (find : Program.Resolver) (symbol : String) extends Kernel find where
  linked : find symbol = some callee

end Vive.C.Views.Mapping
