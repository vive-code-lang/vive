-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Endpoints
import Vive.Compiler.Correspondence.Lexical.Fresh

/-! Reconstruct a statement's next request or its final continuation
    from symbolic values and replies. A completed prediction includes
    the lexical bindings at the next statement. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

inductive Prediction where
  | done (goal : Endpoint Term)
  | pending (name : String) (args : List Term)

def Prediction.valid (post : α → Endpoint) (v : Inputs) (task : Computation α) : Prediction → Prop
  | .done end_ => ∃ x, task = .done x ∧ end_.eval v = post x
  | .pending n args => ∃ k, task = .ask n (args.map (Term.eval v)) k

abbrev Expected (j : Journal) (f : Scope → Computation α) (post : α → Endpoint) (facts : Facts) (view : Prediction) :=
  Fact facts fun v => view.valid post v (j.resume f v)

abbrev Reify (f : Scope → Computation α) (post : α → Endpoint) :=
  (j : Journal) → (facts : Facts) → Result {view // Expected j f post facts view}

abbrev ReifyPure (expected : Scope → Endpoint) :=
  (vars : Scope Term) → (f : Facts) → Result {t : Endpoint Term // Fact f fun v => t.eval v = expected (vars.eval v)}

def Reify.ofPure {f : Scope → α} {post : α → Endpoint} (r : ReifyPure (post ∘ f)) :
    Reify (fun vars => .done (f vars)) post := fun j facts => do
  let ⟨t,h⟩ ← r j.vars facts
  return ⟨.done t,fun v hv => ⟨_,Computation.done_resume,h v hv⟩⟩

abbrev ReifyResult (expected : Scope → Option UInt64 → Endpoint) :=
  (vars : Scope Term) → (facts : Facts) → (w : Option Term) →
  Result {t : Endpoint Term // Fact facts fun v => t.eval v = expected (vars.eval v) (w.map (Term.eval v))}

private theorem result {f : Scope → Option UInt64 → α} {j : Journal} {e : Scalar}
    (h : (e.eval (j.vars.eval v)).replay (j.replies.values v) = .done w rest) :
    j.resume (fun vars => (e.eval vars).bind (fun x => .done (f vars x))) v = .done (f (j.vars.eval v) w) := by
  apply Computation.replay_done (rest := rest)
  simp [Computation.replay_bind,h,View.andThen]

private theorem suspended {f : Scope → Option UInt64 → α} {j : Journal} {e : Scalar}
    (h : (e.eval (j.vars.eval v)).replay (j.replies.values v) = .pending n args) :
    ∃ k, j.resume (fun vars => (e.eval vars).bind (fun x => .done (f vars x))) v = .ask n args k := by
  apply Computation.replay_pending
  simp [Computation.replay_bind,h,View.andThen]

def Reify.scalar (e : Scalar) {f : Scope → Option UInt64 → α} {post : α → Endpoint}
    (r : ReifyResult (fun vars w => post (f vars w))) :
    Reify (fun vars => (e.eval vars).bind (fun x => .done (f vars x))) post := fun j facts => do
  let some view := e.symbolic facts j.vars j.replies | throw "unproved value on this path"
  match view with
  | ⟨.pending n args,h⟩ => return ⟨.pending n args,fun v hv => suspended (h v hv)⟩
  | ⟨.done w _,h⟩ =>
    let ⟨end_,eq⟩ ← r j.vars facts w
    return ⟨.done end_,fun v hv => ⟨_,result (h v hv),eq v hv⟩⟩

end Vive.Compiler.Correspondence.Lexical
