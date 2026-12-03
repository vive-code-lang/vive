-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Parallel.Site

/-! Cancellation scopes for native calls and pthread workers. A
    caller saves its previous state before acquiring private resources,
    invoking the worker, retiring those resources and publishing the
    answer. A new child disables cancellation for its whole lifetime. -/
namespace Vive.Core.Native.Mask

def concurrent (q : CheckedProc) :=
  Parallel.hasGate q || q.decl.threadSafeForeign ||
    (match q.decl.nativeLeaf with | some (.linked w) => w.parallel | _ => false)

def required (p : Checked) := p.procs.any concurrent

inductive Guard where
  | parent (failure : String)
  | child
  deriving DecidableEq

inductive Phase where
  | prepare | invoke | retire | publish
  deriving DecidableEq

/-- The worker and its caller-visible effects. A fallible acquisition
    branches around the body and rejoins the common restoration point. -/
structure Region where
  refusal : Option String := none
  prepare : List String := []
  invoke : String
  retire : List String := []
  publish : List String := []

inductive Statement where
  | disable (guard : Guard)
  | acquire (refusal : String)
  | work (phase : Phase) (lines : List String)
  | endAcquire
  | restore
  | finish (value : String)

def Region.body (r : Region) : List Statement :=
  let indent := if r.refusal.isSome then List.map ("  " ++ ·) else id
  [.work .prepare (indent r.prepare),.work .invoke (indent [r.invoke]),
   .work .retire (indent r.retire),.work .publish (indent r.publish)]

def Region.steps (r : Region) : List Statement :=
  match r.refusal with
  | none => r.body
  | some test => .acquire test :: r.body ++ [.endAcquire]

def parent (failure value : String) (r : Region) :=
  .disable (.parent failure) :: r.steps ++ [.restore,.finish value]

def child (r : Region) :=
  .disable .child :: r.steps ++ [.finish "NULL"]

def Statement.render : Statement → List String
  | .disable (.parent failure) =>
    ["  int prior;", "  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return " ++ failure ++ ";"]
  | .disable .child => ["  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();"]
  | .acquire refusal => ["  bool ok = !(" ++ refusal ++ ");", "  if (ok) {"]
  | .work _ lines => lines
  | .endAcquire => ["  }"]
  | .restore => ["  if (pthread_setcancelstate(prior, NULL)) abort();"]
  | .finish value => ["  return " ++ value ++ ";"]

def render (plan : List Statement) := String.intercalate "\n" (plan.flatMap Statement.render)

end Vive.Core.Native.Mask
