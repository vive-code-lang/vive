-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Running

/-!
# Earlier failed variant tests

Check every incoming edge at a program point. The checked region starts after a failed test of the specified tag.
Further failed tests on the same slot preserve its value through the
remaining alternatives.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference

private def earlierTests (q : CheckedProc) (src tag : Nat) : Nat → List Nat
  | 0 => []
  | i+1 =>
    match q.code[i]? with
    | some (.step (.caseOf at_ other _ false) _ dst) =>
      if at_ == src && other != tag && dst == i+1 then i :: earlierTests q src tag i else []
    | _ => []

private def zone (q : CheckedProc) (dst src tag : Nat) := dst :: earlierTests q src tag dst

private def excludes (dst : List Nat) (src tag from_ : Nat) : Op → Prop
  | .caseOf i t _ false => i = src ∧ (t = tag ∨ from_ ∈ dst)
  | _ => False

private instance : Decidable (excludes d s t i op) := by unfold excludes; split <;> infer_instance

private def incoming (dst : List Nat) (src tag from_ : Nat) : Instr → Prop
  | .jump next => next ∉ dst
  | .step op y z => y ∉ dst ∧ (z ∈ dst → excludes dst src tag from_ op)
  | _ => True

private instance : Decidable (incoming d s t i op) := by unfold incoming; split <;> infer_instance

def Rejected (q : CheckedProc) (pc slot tag : Nat) :=
  0 ∉ zone q pc slot tag ∧ ∀ j ∈ List.range q.code.size, incoming (zone q pc slot tag) slot tag j q.code[j]!

instance (q : CheckedProc) (pc slot tag : Nat) : Decidable (Rejected q pc slot tag) := by
  unfold Rejected
  infer_instance

private theorem Rejected.entered (h : Rejected q dst src tag) {i : Nat} (site : q.code[i]? = some instr) :
    incoming (zone q dst src tag) src tag i instr := by
  obtain ⟨inside,read⟩ := Array.getElem?_eq_some_iff.mp site
  simpa [getElem!_pos q.code i inside,read] using h.2 i (List.mem_range.mpr inside)

private theorem Rejected.tested (h : Rejected q dst src tag) {i : Nat} {b : Bool}
    (site : q.code[i]? = some (.step op y z)) (eq : (if b then y else z) ∈ zone q dst src tag) :
    b = false ∧ excludes (zone q dst src tag) src tag i op := by
  have edge := h.entered site
  cases b
  · exact ⟨rfl,edge.2 eq⟩
  · exact (edge.1 eq).elim

theorem failedTag (ran : runOp policy s m (.caseOf src tag fields false) = .ok out) (fail : out.ok = false) :
    out.slots = s ∧ ∃ actual payload, variantAt s src false = .ok (actual,payload) ∧ actual ≠ tag := by
  obtain ⟨⟨actual,payload⟩,value,result⟩ := Result.bind_ok ran
  by_cases no : actual = tag
  · simp [no,pure,Except.pure] at result
    cases result
    contradiction
  · simp [no,pure,Except.pure] at result
    cases result
    exact ⟨rfl,actual,payload,value,no⟩

private theorem failed (pass : excludes dst src tag i op) (ran : runOp policy s m op = .ok out)
    (fail : out.ok = false) (earlier : i ∈ dst → ∀ payload, variantAt s src false ≠ .ok (tag,payload)) :
    ∀ payload, variantAt out.slots src false ≠ .ok (tag,payload) := by
  unfold excludes at pass
  split at pass <;> try contradiction
  obtain ⟨rfl,reason⟩ := pass
  obtain ⟨same,actual,payload,at_,distinct⟩ := failedTag ran fail
  rw [same]
  rcases reason with rfl | eq
  · intro vs opposite
    rw [opposite] at at_
    cases at_
    contradiction
  · exact earlier eq

private theorem Rejected.avoided (proof : Rejected q dst src tag) (path : Marked.Segment g policy oracle q args n k pc s m h prior)
    (hit : pc ∈ zone q dst src tag) : ∀ payload, variantAt s src false ≠ .ok (tag,payload) := by
  induction path with
  | start => exact (proof.1 hit).elim
  | jump _ fetch _ => exact (proof.entered fetch hit).elim
  | op _ fetch raw ih =>
    obtain ⟨no,from_⟩ := proof.tested fetch hit
    exact failed from_ raw no ih
  | denied _ fetch _ _ =>
    have impossible := (proof.entered fetch).2 hit
    contradiction
  | call _ fetch _ _ _ _ _ | native _ fetch _ _ _ _ _ =>
    have impossible := (proof.tested fetch hit).2
    contradiction

theorem Rejected.ne (proof : Rejected q pc src tag) (past : Running ctx q args pc s m h prior)
    (read : variantAt s src false = .ok (actual,payload)) : actual ≠ tag := by
  obtain ⟨_,_,seg⟩ := past.segment
  intro e
  rw [e] at read
  exact proof.avoided seg (List.mem_cons_self ..) _ read

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
