-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Exhaustion

/-!
# Intervening silent transitions

A request, explicit release, text comparison or return ends the
search. Its preceding transitions are jumps and successful primitive
steps. Each has the declared frame width. The rejection edge of an
exhaustive tag test is infeasible after every alternative is excluded.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def silent (q : CheckedProc) : Op → Bool
  | .call .. | .exchange .. | .host (.textEq ..) => false
  | op => (Marked.releaseAt q op).isNone

def edges (g : Checked) (q : CheckedProc) (pc : Nat) : Instr → List Nat
  | .jump dst => [dst]
  | .step op y n => if silent q op then (if n = pc ∧ exhaustive g q pc op then [y] else [y,n]) else []
  | _ => []


inductive Step (g : Checked) (q : CheckedProc) : (Nat × Slots) → (Nat × Slots) → Prop where
  | jump (size : s.size = q.decl.slots.length) (site : q.code[pc]? = some (.jump dst)) : Step g q (dst,s) (pc,s)
  | op {policy : RunPolicy} (size : s.size = q.decl.slots.length) (site : q.code[pc]? = some (.step op y n))
      (ran : runOp policy s m op = .ok out) (listed : (if out.ok then y else n) ∈ edges g q pc (.step op y n)) :
      Step g q (if out.ok then y else n,out.slots) (pc,s)

private theorem size_of {ctx : Session g σ} (past : Running ctx q args pc s m h prior) : s.size = q.decl.slots.length := by
  obtain ⟨_,active⟩ := past.reached.active
  simpa [Typing.env] using active.physical.size.trans active.physical.width

theorem Step.fromJump {ctx : Session g σ} (past : Running ctx q args pc s m h prior) (hit : q.code[pc]? = some (.jump dst)) :
    Step g q (dst,s) (pc,s) := .jump (size_of past) hit

theorem Step.fromOp {ctx : Session g σ} {op : Op} (past : Running ctx q args pc s m h prior)
    (hit : q.code[pc]? = some (.step op y n)) (quiet : silent q op) (ran : runOp ctx.policy s m op = .ok out) :
    Step g q (if out.ok then y else n,out.slots) (pc,s) := by
  apply Step.op (size_of past) hit ran
  simp only [edges,quiet,↓reduceIte]
  by_cases last : n = pc ∧ exhaustive g q pc op
  · simp [last,exhaustive_passes past last.2 ran]
  · cases out.ok <;> simp [last]

def Finite (g : Checked) (q : CheckedProc) (pc : Nat) (s : Slots) := Acc (Step g q) (pc,s)

theorem Finite.wrongSize (outside : s.size ≠ q.decl.slots.length) : Finite g q pc s := by
  constructor
  intro _ step
  cases step <;> contradiction

def Settled (g : Checked) (q : CheckedProc) (pc : Nat) := ∀ s, Finite g q pc s

def Covered (g : Checked) (q : CheckedProc) (ps : List Nat) := ∀ pc ∈ ps, Settled g q pc

theorem Settled.successors (known : ∀ ins, q.code[pc]? = some ins → ∀ i ∈ edges g q pc ins, Settled g q i) :
    Settled g q pc := by
  intro s
  constructor
  intro _ step
  cases step with
  | jump _ site => exact known _ site _ (List.mem_cons_self ..) _
  | op _ site _ hit => exact known _ site _ hit _

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
