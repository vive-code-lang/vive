-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Bounds
import Vive.Compiler.Correspondence.Marked.Division

/-!
# Words required by a successful lexical comparison

A test can return an answer only when both its operands have a
word value. Binary arithmetic and division also require word
operands throughout the evaluated expression.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def HasWord (env : Tape) (t : Atom) := ∃ w, t.value env = some (Value.word w)

private theorem word {t : Atom} (h : t.word? env = some v) : HasWord env t := by
  cases eq : t.value env <;> simp [Atom.word?,eq] at h
  rename_i v
  cases v <;> try contradiction
  exact ⟨_,eq⟩

theorem operands {test : Test} (valid : test.value env = some b) : HasWord env test.lhs ∧ HasWord env test.rhs := by
  cases left : test.lhs.word? env <;> cases right : test.rhs.word? env <;> simp [Test.value,left,right] at valid
  exact ⟨word left,word right⟩

private theorem binary {x y : Atom} (seen : HasWord env (.binary op x y)) : HasWord env x ∧ HasWord env y := by
  obtain ⟨_,hit⟩ := seen
  simp only [Atom.value] at hit
  cases hx : x.value env <;> simp [hx] at hit
  rename_i a
  cases a <;> try contradiction
  cases hy : y.value env <;> simp [hy] at hit
  rename_i b
  cases b <;> try contradiction
  exact ⟨⟨_,hx⟩,⟨_,hy⟩⟩

def needs (t : Atom) (arg : Atom) :=
  if t = arg then true else
    match arg with
    | .binary _ x y => needs t x || needs t y
    | _ => false

theorem needed (read_ : HasWord env x) (yes : needs t x) : HasWord env t := by
  induction x <;> unfold needs at yes <;> split at yes <;> first | contradiction | (subst t; exact read_) | skip
  rename_i op x y left right _
  obtain ⟨a,b⟩ := binary read_
  rcases Bool.or_eq_true_iff.mp yes with h | h
  · exact left a h
  · exact right b h

def tested (fs : Marked.Facts) (t : Atom) := fs.any fun (u,_) => needs t u.lhs || needs t u.rhs

theorem tested_word (valid : Marked.Holds env fs) (yes : tested fs t) : HasWord env t := by
  obtain ⟨⟨u,bit⟩,mem,ok⟩ := List.any_eq_true.mp yes
  obtain ⟨left,right⟩ := operands (valid _ mem)
  rcases Bool.or_eq_true_iff.mp ok with proof | proof
  · exact needed left proof
  · exact needed right proof

def defined (fs : Marked.Facts) (t : Atom) :=
  if tested fs t then true else
    match t with
    | .literal _ | .present _ => true
    | .binary _ x y => defined fs x && defined fs y
    | .division _ x y => defined fs x && decide ((Test.nonzero y).known fs = some true)
    | _ => false

private theorem division (l : HasWord env x) (r : (Test.nonzero y).value env = some true) : HasWord env (.division rem x y) := by
  obtain ⟨a,left⟩ := l
  obtain ⟨b,right⟩ := (operands r).2
  change Atom.value env y = some (.word b) at right
  have nonzero : b ≠ 0 := by intro eq; simp [Test.nonzero,Test.value,Atom.word?,Atom.value,Core.IR.Cmp.eval,right,eq] at r
  exact ⟨if rem then a%b else a/b,by simp [Atom.value,left,right,nonzero]⟩

theorem defined_word (valid : Marked.Holds env fs) (yes : defined fs t) : HasWord env t := by
  induction t <;> unfold defined at yes <;> split at yes <;> first
    | exact tested_word valid (by assumption)
    | contradiction
    | exact ⟨_,rfl⟩
    | skip
  · rename_i op x y left right _
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨a,l⟩ := left h
    obtain ⟨b,r⟩ := right k
    exact ⟨op.eval a b,by simp [Atom.value,l,r]⟩
  · rename_i rem x y left right _
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp yes
    exact division (left h) (Test.known_sound valid (of_decide_eq_true k))

theorem bounds (valid : Marked.Holds env fs) (seen : defined fs t) (cover : Covers fs d t) :
    (Kind.word d).holds owner (Atom.value env t) := by
  obtain ⟨w,h⟩ := defined_word valid seen
  exact ⟨w,h,cover.contains h valid⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results
