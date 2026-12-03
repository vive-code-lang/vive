-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Projection

/-! The inferred range of an expression can be unrestricted, empty
    or a declared shape. A task group returns the denied packet or
    a sequence of joined fields in launch order. -/
namespace Vive.Compiler.Correspondence.Lexical
deriving instance DecidableEq for Shape

namespace Results


inductive Range where
  | any
  | empty
  | launched (success : Option Shape)
  | shape (d : Shape)
  deriving DecidableEq

def Range.fits : Range → Packet → Prop
  | .any, _ => True
  | .empty, _ => False
  | .launched success, xs => xs = [1,0] ∨ ∃ fields, xs = 0::fields ∧ ∀ d, success = some d → d.contains fields
  | .shape d, xs => d.contains xs

def Range.accepts (r : Range) : Option Packet → Prop
  | none => True
  | some ws => r.fits ws

def Range.join (a b : Range) : Range :=
  if a = .empty then b else if b = .empty ∨ a = b then a else .any

theorem Range.join_left {a b : Range} (h : a.fits xs) : (a.join b).fits xs := by
  unfold join
  split
  · rename_i eq
    subst a
    contradiction
  · split
    · exact h
    · trivial

theorem Range.join_right {a b : Range} (h : b.fits xs) : (a.join b).fits xs := by
  unfold join
  split
  · exact h
  · split
    · rename_i eq
      rcases eq with eq|rfl
      · subst b
        contradiction
      · exact h
    · trivial

def Range.within (r : Range) (shape : Shape) := r = .empty ∨ r = .shape shape

instance (r : Range) (shape : Shape) : Decidable (r.within shape) := by unfold Range.within; infer_instance

theorem Range.contains {r : Range} (fits : r.fits xs) (inside : r.within d) : d.contains xs := by
  rcases inside with rfl|rfl
  · contradiction
  · exact fits

namespace Range

def product : Range → Range → Range
  | .shape d, .shape e => .shape (d.product e)
  | _,_ => .any

theorem pair {a b : Range} (x : a.fits u) (y : b.fits v) : (product a b).fits (u++v) := by
  cases a <;> cases b <;> try trivial
  exact Shape.product_iff.mpr ⟨_,_,rfl,x,y⟩

private theorem drop {r : Row} (h : r.holds xs) (n : Nat) : Row.holds (r.drop n) (xs.drop n) := by
  induction n generalizing r xs with
  | zero => simpa
  | succ n ih => cases r <;> cases xs <;> try trivial
                 exact ih h.2

private theorem take {r : Row} (h : r.holds xs) (n : Nat) : Row.holds (r.take n) (xs.take n) := by
  induction n generalizing r xs with
  | zero => trivial
  | succ n ih => cases r <;> cases xs <;> try trivial
                 exact ⟨h.1,ih h.2⟩

def project (p : Projection) : Range → Range
  | .shape d => if ∀ x ∈ d.rows, p.get x ∈ p.shape.rows then .shape p.shape else .any
  | _ => .any

theorem field {r : Range} (x : r.fits ws) (p : Projection) : (project p r).fits (p.get ws) := by
  cases r <;> try trivial
  simp only [project]
  split
  · rename_i bound
    obtain ⟨row,seen,ok⟩ := x
    exact ⟨_,bound row seen,take (drop ok p.offset) p.shape.width⟩
  · trivial

private def tail (d : Shape) : Shape where
  width := d.width-1
  rows := d.rows.map (·.drop 1)
  sized := by
    intro row inside
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp inside
    simp [d.sized x mem]

def payload : Range → Option Shape
  | .shape d => some (tail d)
  | .launched s => s
  | _ => none

private theorem fields {r : Range} (ok : r.fits (0::xs)) (known : r.payload = some d) : d.contains xs := by
  cases r <;> try contradiction
  case shape =>
    cases known
    obtain ⟨row,seen,value⟩ := ok
    exact ⟨_,List.mem_map.mpr ⟨row,seen,rfl⟩,drop value 1⟩
  case launched =>
    rcases ok with denied|⟨_,eq,given⟩
    · cases denied
    · cases eq; exact given d known

def merge (remaining child : Range) : Option Shape :=
  match child with
  | .shape d => remaining.payload.map d.product
  | _ => none

theorem appended {remaining child : Range} (rest : remaining.fits (0::xs)) (w : child.fits ys) :
    (launched (merge remaining child)).fits (0::ys++xs) := by
  refine Or.inr ⟨_,rfl,?_⟩
  intro shape found
  cases child <;> try contradiction
  obtain ⟨_,exists_,rfl⟩ := Option.map_eq_some'.mp found
  exact Shape.product_iff.mpr ⟨_,_,rfl,w,fields rest exists_⟩

def unpacked (inferred : Option Shape) (wanted : Shape) := if inferred = some wanted then Range.shape wanted else .any

end Range
end Results

end Vive.Compiler.Correspondence.Lexical
