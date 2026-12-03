-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Term
import ViveProofs.Inference.Discovery.Nested

/-! An alias of a formal or monomorphic call result keeps its
    original signature cell. Conditions on projections through
    such aliases contribute clauses on that original receiver. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal (sequence)

def block (lang : Language) (out : Var) (vars : Variables) (stmts : List Stmt) :=
  Clause.fact (fun σ => ∃ Γ, Block lang (Contract lang σ) (σ out) (names vars σ) stmts Γ)

inductive Body (lang : Language) (out : Var) : Variables → List Stmt → Clauses → Prop where
  | nil : Body lang out vars [] []
  | static (h : Script lang vars.keys xs last) : Body lang out vars xs [block lang out vars xs]
  | ret (h : Term lang vars e (some out) ref cs) (tail : Body lang out vars rest ds) :
      Body lang out vars (.ret site (some e) :: rest) (cs ++ ds)
  | alias (src : Term lang vars e none (some v) cs) (tail : Body lang out (vars.insert t.text v) rest ds) :
      Body lang out vars (.bind t none e :: rest) (cs ++ ds)
  | capture (src : Term lang vars e none (some v) cs) (tail : Body lang out (vars.insert t.text v) rest ds) :
      Body lang out vars (.capture t e :: rest) (cs ++ ds)

def Processes (lang : Language) (vars : Variables) (out : Var) (stmts : List Stmt) (cs : Clauses) :=
  ∀ {n old} (q : Snapshot old), Incoming n lang vars q → out < n →
    Step n q (sequence (next out) stmts q).2 cs

private theorem plain (h : Script lang vars.keys xs last) : Processes lang vars out xs [block lang out vars xs] := by
  intro n old q ins slot
  have generated := (script_generates h out q ins.inputs (Nat.lt_of_lt_of_le slot ins.size)).discard
  rw [ins.names] at generated
  refine .fact ins.size ?_ generated
  intro σ τ eq
  dsimp only
  rw [ins.frame.headers.contracts σ τ eq,eq _ slot,ins.frame.names σ τ eq]

theorem Read.alias {q : Snapshot old} (ins : Incoming n lang vars q) (r : Read n q pair (some v) cs) (t : Token) :
    let z := introduce pair.2 t pair.1
    Step n q z cs ∧ Incoming n lang (vars.insert t.text v) z := by
  have sub := r.after ins
  refine ⟨r.toStep.locals _,ins.frame.insert (r.slot v rfl) _,sub.language,?_,sub.size,sub.bounded⟩
  change pair.2.locals.insert t.text pair.1 = _
  rw [sub.locals,r.value]

private theorem aliased (src : Term lang vars e none (some v) cs)
    (more : Processes lang (vars.insert t.text v) out rest ds) :
    Processes lang vars out (.bind t none e :: rest) (cs ++ ds) := by
  intro n old q ins slot
  have read := src.produces q ins (by simp [Allocated]) false
  obtain ⟨one,after⟩ := read.alias ins t
  exact one.then (more _ after slot)

theorem Body.processes (h : Body lang out vars xs cs) : Processes lang vars out xs cs := by
  induction h with
  | nil => exact fun _q h _ => .skip h.size h.bounded
  | static h => exact plain h
  | ret h _ ih =>
    intro n old q ins slot
    have read := h.produces q ins (by simpa [Allocated] using slot) false
    exact read.toStep.then (ih _ (read.after ins) slot)
  | alias src _ ih => exact aliased src ih
  | capture src _ ih =>
    intro n old q ins slot
    exact aliased src ih q ins slot

theorem Body.scanned {q : Snapshot old} {xs : Array Stmt}
    (h : Body lang out vars xs.toList cs) (ins : Incoming n lang vars q) (slot : out < n) :
    Step n q (scan xs out q).2 cs := by
  rw [scan_sequence]
  exact h.processes q ins slot

end ViveProofs.Inference.Discovery.Conditional
