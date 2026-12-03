-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Steps
import ViveProofs.Inference.Discovery.Rules

/-! Both a procedure formal and a direct local alias designate
    an original signature cell. A fixed lexical environment
    specifies which cell each such name denotes. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

abbrev Variables := Std.HashMap String Var

def names (vars : Variables) (σ : Assignment) : Names := fun k => vars[k]?.map σ

structure Frame (n : Nat) (lang : Language) (vars : Variables) : Prop where
  headers : Headers n lang
  locals : ∀ (name : String) v, vars[name]? = some v → v < n

theorem Frame.names (h : Frame n lang vars) : Captures n (Conditional.names vars) := by
  intro σ τ eq
  funext k
  unfold Conditional.names
  cases hit : vars[k]? with
  | none => rfl
  | some v => exact congrArg some (eq _ (h.locals _ _ hit))

theorem Frame.insert (h : Frame n lang vars) (slot : v < n) (k : String) : Frame n lang (vars.insert k v) := by
  refine ⟨h.headers,?_⟩
  intro name v' hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit
    exact slot
  · exact h.locals name v' hit

structure Incoming (n : Nat) (lang : Language) (vars : Variables) (q : Data) : Prop where
  frame : Frame n lang vars
  language : Discovery.language q = lang
  locals : q.locals = vars
  size : n ≤ width q
  bounded : Discovery.bounded q

theorem Incoming.after {q z : Snapshot old} (h : Incoming n lang vars q) (g : Growth q z) (same : z.locals = q.locals) :
    Incoming n lang vars z :=
  ⟨h.frame,g.language.trans h.language,same.trans h.locals,Nat.le_trans h.size g.size,g.bounded⟩

theorem Incoming.inputs (h : Incoming n lang vars q) : Inputs lang vars.keys q := by
  refine ⟨h.language,h.bounded,h.frame.headers.grow h.size,?_,?_⟩
  · intro k i hit
    rw [h.locals] at hit
    exact Nat.lt_of_lt_of_le (h.frame.locals k i hit) h.size
  · intro k mem
    have known_ := Std.HashMap.mem_keys.mp mem
    rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?] at known_
    rw [h.locals]
    exact Option.isSome_iff_exists.mp known_

theorem Incoming.names (h : Incoming n lang vars q) : named q = Conditional.names vars := by
  unfold named Conditional.names
  rw [h.locals]

structure Read (n : Nat) (q : Snapshot old) (pair : Var × Snapshot old) (ref : Option Var) (cs : Clauses) : Prop
    extends Step n q pair.2 cs where
  slot : Allocated n ref
  result : ∀ v, ref = some v → pair.1 = v
  locals : pair.2.locals = q.locals

theorem Read.after (r : Read n q pair ref cs) (h : Incoming n lang vars q) : Incoming n lang vars pair.2 :=
  h.after r.growth r.locals

theorem Read.value (h : Read n q pair (some v) cs) : pair.1 = v := h.result _ rfl

def connects (v : Var) (expected : Option Var) := Clause.fact (fun σ => Matches expected σ (σ v))

theorem attach_step {q : Snapshot old} (size : n ≤ width q) (b : bounded q) (slot : v < n) (allowed : Allocated n expected) :
    Read n q (attach v expected q) (some v) [connects v expected] := by
  have result := attach_reads b v (Nat.lt_of_lt_of_le slot size) (allowed.grow size)
  refine ⟨.fact size ?_ (result.discard.congr (by simp)),by simpa [Allocated] using slot,?_,result.locals⟩
  · intro σ τ agree
    dsimp only
    rw [allowed.stable σ τ agree,agree _ slot]
  · intro v' eq
    cases Option.some.inj eq
    cases expected <;> rfl

def ordinary (lang : Language) (vars : Variables) (e : Expr) (expected : Option Var) :=
  Clause.fact (fun σ => ∃ t, Value (Contract lang σ) (names vars σ) e t ∧ Matches expected σ t)

theorem static_step {q : Snapshot old} (h : Incoming n lang vars q) (form : Static lang vars.keys e)
    (slots : Allocated n expected) (defer) : Read n q (probe e expected defer q) none [ordinary lang vars e expected] := by
  have out := generates form q h.inputs expected (slots.grow h.size) defer
  refine ⟨.fact h.size ?_ ?_,by simp [Allocated],by simp,out.locals⟩
  · intro σ τ eq
    dsimp only
    rw [h.frame.headers.contracts σ τ eq,h.frame.names σ τ eq,slots.stable σ τ eq]
  · have step := out.discard
    unfold wanted at step
    rwa [h.names] at step

end ViveProofs.Inference.Discovery.Conditional
