-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Exclusion

/-! The runtime tag of a typed variant belongs to its declared
alternatives. Once earlier tests have excluded the others, the
remaining tag must succeed. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
open FrameOccupancy.Composition (layout source_slot)
variable {g : Checked} {ctx : Session g σ}

private def count (g : Checked) (q : CheckedProc) (src : Nat) : Option Nat :=
  match layout g.records q.decl.slots[src]!.ty with
  | .choice tags => some tags.length
  | _ => none

private theorem index (at_ : ctx.Reached q pc s m h) (exists_ : count g q src = some n)
    (value : variantAt s src false = .ok (t,vs)) : t < n := by
  unfold count at exists_
  split at exists_ <;> try contradiction
  rename_i labels shape
  cases exists_
  obtain ⟨_,active⟩ := at_.active
  obtain ⟨v,read,result⟩ := Result.bind_ok value
  have ty : (Typing.env g q.decl ctx.notes.plan).ty src = q.decl.slots[src]!.ty := by
    simp [Typing.env,Typing.Env.ty,Typing.Env.slot,List.getElem!_eq_getElem?_getD]
  have valid := (active.physical.slot src).typed _ (source_slot read)
  rw [ty] at valid
  change FrameOccupancy.Composition.Shaped g.records (layout g.records q.decl.slots[src]!.ty) v at valid
  rw [shape] at valid
  cases valid with
  | choice tag _ =>
    cases result
    exact (List.getElem?_eq_some_iff.mp tag).1

private def excludesOthers (q : CheckedProc) (pc src want size : Nat) :=
  ∀ t ∈ List.range size, t ≠ want → Rejected q pc src t

private instance : Decidable (excludesOthers q pc s t n) := by unfold excludesOthers; infer_instance

def exhaustive (g : Checked) (q : CheckedProc) (pc : Nat) : Op → Bool
  | .caseOf src t _ false => (count g q src).any (fun size => decide (excludesOthers q pc src t size))
  | _ => false

theorem exhaustive_passes (past : Running ctx q args pc s m h prior) (valid : exhaustive g q pc op)
    (ran : runOp ctx.policy s m op = .ok out) : out.ok = true := by
  cases fail : out.ok
  · unfold exhaustive at valid
    split at valid <;> try contradiction
    rename_i src t fields
    cases tags : count g q src <;> simp only [tags,Option.any] at valid <;> try contradiction
    obtain ⟨_,n,values,read,other⟩ := failedTag ran fail
    have bound := index past.reached tags read
    have rejected := of_decide_eq_true valid n (List.mem_range.mpr bound) other
    exact ((rejected.ne past read) rfl).elim
  · rfl

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
