-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Directory

/-! A bucket head and its successor links encode a list of
    indices. The same relation describes the free list. A path
    split gives the predecessor address needed for a splice. -/
namespace Vive.Core.Reference.Library.WordSet

def encode (i : Nat) := (i+1).toUInt64
def first : List Nat → UInt64
  | [] => 0
  | i::_ => encode i
def pred (p : Addr) : List Nat → Addr
  | [] => p
  | i::rest => pred (.link i) rest

structure Cut where
  before : List Nat
  rest : List Nat
def Cut.keep (i : Nat) (c : Cut) := {c with before := i::c.before}
def Cut.split (accept : Nat → Bool) : List Nat → Cut
  | [] => ⟨[],[]⟩
  | i::is => if accept i then ⟨[],i::is⟩ else (split accept is).keep i
def found (c : Cut) := c.rest.head?

theorem Cut.agree {p q : Nat → Bool} (h : ∀ i∈xs,p i=q i) : Cut.split p xs=Cut.split q xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [Cut.split,Cut.split,h i (.head _),ih (fun j k => h j (.tail _ k))]

theorem Cut.halves (p : Nat → Bool) (xs) : xs=(Cut.split p xs).before++(Cut.split p xs).rest := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [Cut.split]; split
    · rfl
    · exact congrArg (List.cons i) ih

theorem Cut.first (p : Nat → Bool) (xs) : found (Cut.split p xs) = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [Cut.split,List.find?_cons]
    cases p i
    · exact ih
    · rfl

inductive Walk (d : Links) : Addr → List Nat → Prop where
  | nil : d p=0 → Walk d p []
  | more : d p=encode i → Walk d (.link i) tail → Walk d p (i::tail)

variable {p q : Addr} {a b xs ys : List Nat} {d e : Links}
theorem Walk.head (t : Walk d p xs) : d p=first xs := by cases t <;> assumption
theorem Walk.next (t : Walk d p (i::xs)) : Walk d (.link i) xs := by cases t; assumption
theorem Walk.rest (t : Walk d p (a++b)) : Walk d (pred p a) b := by
  induction a generalizing p with
  | nil => exact t
  | cons _ _ ih => exact ih t.next
theorem Walk.copy (t : Walk d p xs) (init : e q=d p) (keep : ∀ i∈xs, e (.link i)=d (.link i)) : Walk e q xs := by
  induction t generalizing q with
  | nil k => exact .nil (init.trans k)
  | more at_ tail ih => exact .more (init.trans at_) (ih (keep _ (.head _)) (fun i h => keep i (.tail _ h)))

def Avoid (p : Addr) (xs : List Nat) := ∀ i ∈ xs, p ≠ .link i
theorem Avoid.root (r : Root) (xs : List Nat) : Avoid (.head r) xs := fun _ _ => by simp
theorem Avoid.out (h : i∉xs) : Avoid (.link i) xs := fun _ t e => h (Addr.link.inj e ▸ t)
theorem Avoid.pred (h : Avoid p ys) (apart : ∀ i∈xs, i∉ys) : Avoid (pred p xs) ys := by
  induction xs generalizing p with
  | nil => exact h
  | cons i is ih => exact ih (out (apart i (.head _))) (fun _ t => apart _ (.tail _ t))

theorem pred_address (p : Addr) (xs : List Nat) : pred p xs = p ∨ ∃ i∈xs, pred p xs = .link i := by
  induction xs generalizing p with
  | nil => left; rfl
  | cons i is ih =>
    right
    rcases ih (.link i) with e | ⟨j,k,e⟩
    · exact ⟨i,.head _,e⟩
    · exact ⟨j,.tail _ k,e⟩
theorem pred_ne (ne : p≠q) (avoid : Avoid p xs) : p≠pred q xs := by
  rcases pred_address q xs with e | ⟨i,t,e⟩
  · rwa [e]
  · rw [e]; exact avoid i t
theorem pred_append (p : Addr) (xs ys : List Nat) : pred p (xs++ys)=pred (pred p xs) ys := by
  induction xs generalizing p <;> simp_all [pred]

theorem Walk.write (t : Walk d p xs) (ne : p≠q) (keep : Avoid q xs) (v : UInt64) :
    Walk (WordSet.write d q v) p xs :=
  t.copy (other _ ne _) (fun _ h => other _ (Ne.symm (keep _ h)) _)

private theorem Walk.splice (t : Walk d p (a++b)) (unique : a.Nodup) (initial : Avoid p a)
    (rest : Walk (WordSet.write d (pred p a) v) (pred p a) ys) : Walk (WordSet.write d (pred p a) v) p (a++ys) := by
  induction a generalizing p with
  | nil => exact rest
  | cons i is ih =>
    have outside := initial i (.head _)
    have tail : Avoid p is := fun j h => initial j (.tail _ h)
    exact .more ((other d (pred_ne outside tail) v).trans t.head)
      (ih t.next unique.of_cons (Avoid.out (List.nodup_cons.mp unique).1) rest)

def separate (xs ys : List Nat) := ∀ i ∈ xs, i ∉ ys
theorem halves (u : (a++b).Nodup) : a.Nodup ∧ b.Nodup ∧ separate a b := by
  obtain ⟨h,k,t⟩ := List.pairwise_append.mp u
  exact ⟨h,k,fun i x y => t i x i y rfl⟩

theorem Walk.remove (t : Walk d (.head r) (a++i::b)) (unique : (a++i::b).Nodup) :
    Walk (WordSet.write d (pred (.head r) a) (d (.link i))) (.head r) (a++b) := by
  obtain ⟨u,_,apart⟩ := halves unique
  have h : Avoid (pred (.head r) a) (i::b) := (Avoid.root _ _).pred apart
  apply t.splice u (Avoid.root _ _)
  exact t.rest.next.copy (same ..) (fun _ in_ => other _ (Ne.symm (h _ (.tail _ in_))) _)

def insertLink (d : Links) (p : Addr) (i : Nat) := write (write d (.link i) (d p)) p (encode i)
theorem Walk.insert (t : Walk d (.head r) (a++b)) (unique : (a++b).Nodup) (fresh : i∉a++b) :
    Walk (insertLink d (pred (.head r) a) i) (.head r) (a++i::b) := by
  let pos := pred (.head r) a
  have before := t.write (by simp) (Avoid.out fresh) (d pos)
  have ne : .link i ≠ pos := pred_ne (by simp) (Avoid.out (fun h => fresh (List.mem_append_left _ h)))
  obtain ⟨u,_,apart⟩ := halves unique
  have skip : Avoid pos b := (Avoid.root _ _).pred apart
  apply before.splice u (Avoid.root _ _)
  refine .more (same ..) ?_
  apply t.rest.copy
  · rw [other _ ne,same]
  · intro j mem
    rw [other _ (Ne.symm (skip j mem)),other _ (Ne.symm (Avoid.out fresh j (List.mem_append_right _ mem)))]

end Vive.Core.Reference.Library.WordSet
