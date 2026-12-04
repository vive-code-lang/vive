-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Comparisons

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference
open Refinement (Contracts)
open Vive.ControlFlow (children)
open Optimization.WordFacts.Physical (AtFrame)
variable {q : CheckedProc} {pc : Nat} {total : Std.HashSet String} {rules : Contracts}
abbrev next (q : CheckedProc) (total : Std.HashSet String) (rules : Contracts) := children (outgoing q total rules (context q))

private theorem located (h : q.code[pc]? = some ins) : q.code[pc]! = ins := by simp [getElem!_def,h]

theorem Path.jump (seen : Path q total rules (context q) pc) (site : q.code[pc]? = some (.jump dst)) :
    Path q total rules (context q) dst :=
  seen.follow (by simp [children,outgoing,Refinement.targets,located site,Instr.successors,Instr.edges])

private def Allowed (q : CheckedProc) (total : Std.HashSet String) (rules : Contracts) (pc : Nat) (op : Op) (ok : Bool) :=
  (∀ cmp a b dir, op = .cmp cmp a b → compared q rules pc cmp a b = some dir → ok = dir) ∧
  (∀ name ts args, op = .call name ts args [] → total.contains name → ok = true)

private theorem advance (seen : Path q total rules (context q) pc) (site : q.code[pc]? = some (.step op y n))
    (allow : ok = true ∨ op.canTakeFailure ∨ y = n) (taken : Allowed q total rules pc op ok) :
    Path q total rules (context q) (if ok then y else n) := by
  have usual : (if ok then y else n) ∈ Instr.successors (.step op y n) := by
    cases ok <;> rcases allow with yes|can|rfl <;> first | contradiction | simp_all [Instr.successors,Instr.edges]
  apply seen.follow
  simp only [children,outgoing,Refinement.targets,located site]
  split
  · contradiction
  · rename_i cmp a b i j same
    cases same
    change (if ok then _ else _) ∈ (compared q rules pc cmp a b).elim _ _
    cases get : compared q rules pc cmp a b with
    | none => cases ok <;> simp
    | some dir => simp [taken.1 _ _ _ _ rfl get]
  · rename_i name ts args i j same
    cases same
    by_cases h : total.contains name
    · simp [h,taken.2 _ _ _ rfl h]
    · simpa [h] using usual
  · exact usual

variable (seen : Path q total rules (context q) pc)
include seen

theorem Path.operation (src : Sources q rules pc s) (proper_ : Proper rules)
    (frame : AtFrame (context q) pc s) (visit : Vive.Analysis.Visit (RawStep q policy) init pc s)
    (site : q.code[pc]? = some (.step op y n)) (raw : runOp policy s m op = .ok out) :
    Path q total rules (context q) (if out.ok then y else n) := by
  refine advance seen site ((runOp_outcome raw).imp_right Or.inl) ⟨?_,?_⟩
  · rintro cmp a b dir rfl result_
    exact comparison src proper_ frame visit site result_ raw
  · rintro name ts args rfl
    contradiction

theorem Path.call (site : q.code[pc]? = some (.step (.call name ts args ws) y n))
    (quiet_ : total.contains name → ws = [] → ok = true) : Path q total rules (context q) (if ok then y else n) := by
  apply advance seen site (.inr (.inl rfl))
  exact ⟨by simp,fun _ _ _ eq got => by cases eq; exact quiet_ got rfl⟩

theorem Path.denied (site : q.code[pc]? = some (.step op y n)) (maybe : MayDeny op) : Path q total rules (context q) n := by
  apply advance (ok := false) seen site (.inr (.inl (by cases maybe <;> rfl)))
  cases maybe <;> exact ⟨by simp,by simp⟩

omit seen

def possible (ins : Instr) := match ins with
  | .step (.protocol app) y n => (show Op from .protocol app).canTakeFailure || y == n
  | _ => true

theorem Path.scheduled (seen : Path q total rules (context q) pc) (schedule : q.code.all possible)
    (site : q.code[pc]? = some (.step op y n)) (event : Provider.Observed q.decl op s ok t) :
    Path q total rules (context q) (if ok then y else n) := by
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp site
  have legal := Array.all_eq_true.mp schedule pc hi
  rw [eq] at legal
  refine advance seen site ?_ ?_
  · cases event <;> first | exact .inl rfl | exact .inr (.inl rfl) | skip
    right
    simpa [possible] using legal
  · cases event <;> exact ⟨by simp,by simp⟩

end ViveProofs.Packages.Refinements
