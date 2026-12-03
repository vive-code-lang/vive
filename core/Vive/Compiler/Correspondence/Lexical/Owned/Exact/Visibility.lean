-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Value

/-!
# Public values of a lexical call

A caller receives the formal lanes of a reply. Its source expressions
use the public inputs and the previously supplied replies. Check that
every such read is in range. This permits the actual invocation to
use a larger private frame and have more replies later in its history.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

structure Projection where
  first : Nat
  size : Nat
  grants : List Nat

def Projection.contains (p : Projection) (i : Nat) := decide ((p.first ≤ i ∨ i ∈ p.grants) ∧ i < p.size)

def Projection.project (p : Projection) (s : Slots) : Slots :=
  (Array.range p.size).map fun i => if p.first ≤ i ∨ i ∈ p.grants then s[i]! else none

@[simp] theorem Projection.length (p : Projection) : (p.project s).size = p.size := by simp [project]

theorem Projection.slot (p : Projection) {i : Nat} :
    (p.project s)[i]! = if p.contains i then s[i]! else none := by
  by_cases bound : i < p.size
  · rw [getElem!_pos _ _ (by simpa)]
    simp [project,contains,bound]
  · rw [getElem!_neg (p.project s) i (by simpa only [length] using bound)]
    simp [contains,bound]; rfl

def entire (n : Nat) : Projection := ⟨0,n,[]⟩

@[simp] theorem entire_project (s : Slots) : (entire s.size).project s = s := by
  apply Array.ext (by simp [entire])
  intro i h live
  simp [Projection.project,entire,getElem!_pos s i live]

theorem entry_project (q : CheckedProc) (a : Slots) : (entire a.size).project (entrySlots q a) = a := by
  apply Array.ext (by simp [entire])
  intro i h live
  rw [←getElem!_pos ((entire a.size).project (entrySlots q a)) i h,Projection.slot,if_pos (by simp [Projection.contains,entire,live])]
  rw [←getElem!_pos a i live]
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,entrySlots,Array.getElem?_append_left live]

abbrev Responses := Target → Projection

def project (read : Responses) (r : Exchange) := {r with returned := (read r.name).project r.returned}
def ranges (read : Responses) (calls : List Exchange) := calls.map fun r => read r.name

def visible (width : Nat) (replies : List Projection) : Atom → Bool
  | .vacant | .emptyRecord | .literal _ => true
  | .input i => decide (i < width)
  | .reply n i => replies[n]?.any (·.contains i)
  | .binary _ x y | .consField x y | .division _ x y | .element x y => visible width replies x && visible width replies y
  | .present x | .field x _ | .deref x | .alternative _ x | .reference x | .length x => visible width replies x
  | .window root first count => visible width replies root && visible width replies first && visible width replies count

def initial (width : Nat) (read : Responses) (s : Slots) (prior : List Exchange) : Tape :=
  ⟨(entire width).project s,prior.map (project read)⟩

theorem same {read : Responses} {prior future : List Exchange} {x : Atom} (ok : visible width (ranges read prior) x) :
    x.value (initial width read s prior) = x.value ⟨s,prior ++ future⟩ := by
  induction x with
  | input i => simp [Atom.value,initial,Projection.slot,entire,Projection.contains,of_decide_eq_true ok]
  | reply n i =>
    cases hit : prior[n]? with
    | none => simp [visible,ranges,hit] at ok
    | some r =>
      have bound := (List.getElem?_eq_some_iff.mp hit).1
      have inside : (read r.name).contains i := by simpa [visible,ranges,hit] using ok
      simp [initial,Atom.value,List.getElem?_append_left bound,hit,project,Projection.slot,inside]
  | vacant | literal | emptyRecord => rfl
  | binary _ _ _ ih sub | division _ _ _ ih sub | consField _ _ ih sub | element _ _ ih sub =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Atom.value,ih left,sub right]
  | deref _ ih | field _ _ ih | present _ ih | alternative _ _ ih | reference _ ih | length _ ih =>
    simp only [Atom.value,ih ok]
  | window _ _ _ a b c =>
    simp only [visible,Bool.and_eq_true] at ok
    simp only [Atom.value,a ok.1.1,b ok.1.2,c ok.2]

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
