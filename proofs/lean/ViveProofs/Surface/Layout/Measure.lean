-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

/-! Finite word counts. A cached value already has a physical
    width. An expanded product concatenates its fields. A sum
    reserves a tag and enough space for its largest payload. -/
namespace ViveProofs.Surface.Layout
open Vive.Surface

abbrev Fields := Array (String × Ty)
abbrev Variants := Array (String × Array Ty)

def product (value : Ty → Nat) (fields : Fields) := fields.foldl (fun n f => n + value f.2) 0

def payload (value : Ty → Nat) (types : Array Ty) := types.foldl (fun n ty => n + value ty) 0

def largest (value : Ty → Nat) (variants : Variants) := variants.foldl (fun n v => max n (payload value v.2)) 0

def Atom : Ty → Prop
  | .named _ | .result .. => False
  | _ => True

inductive Measure (env : TypeEnv) : Ty → Nat → Prop where
  | known (slot : env.layouts[n]? = some layout) : Measure env (.named n) layout.width
  | product (pending : env.layouts[n]? = none) (decl : env.records[n]? = some fs) (size : Ty → Nat)
      (fields : ∀ f ∈ fs, Measure env f.2 (size f.2)) : Measure env (.named n) (product size fs)
  | variant (pending : env.layouts[n]? = none) (ordinary : env.records[n]? = none) (decl : env.sums[n]? = some vs)
      (size : Ty → Nat) (arms : ∀ arm ∈ vs, ∀ t ∈ arm.2, Measure env t (size t)) :
      Measure env (.named n) (1 + largest size vs)
  | scalar (plain : env.layouts[n]? = none) (simple : env.records[n]? = none) (unary : env.sums[n]? = none) :
      Measure env (.named n) 1
  | result (ok : Measure env a m) (err : Measure env b n) : Measure env (.result a b) (1 + max m n)
  | atom (plain : Atom ty) : Measure env ty 1

def read? (env : TypeEnv) := ValueLayout.words? env.layouts env.records env.sums

def Count (read : Option Nat) (every : Prop) (total : Nat) := ∀ n, read = some n ↔ every ∧ n = total

theorem Count.of_read (x : Option Nat) : Count x x.isSome (x.getD 0) := by cases x <;> simp [Count,eq_comm]

theorem Count.fold {get : α → Option Nat} {valid : α → Prop} {size : α → Nat} (op : Nat → Nat → Nat)
    (xs : Array α) (start : Nat) (rule : ∀ x ∈ xs, Count (get x) (valid x) (size x)) :
    Count (xs.foldlM (fun a x => return op a (← get x)) start) (∀ x ∈ xs, valid x)
      (xs.foldl (fun a x => op a (size x)) start) := by
  rw [←Array.foldlM_toList,←Array.foldl_toList]
  simp only [←Array.mem_toList] at rule ⊢
  generalize xs.toList = ys at rule ⊢
  induction ys generalizing start with
  | nil => simp [Count,eq_comm]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at rule
    intro n
    cases read : get x with
    | none =>
      have missing : ¬ valid x := fun v => by simpa [read] using (rule.1 _).mpr ⟨v,rfl⟩
      simp [read,missing]
    | some y =>
      obtain ⟨yes,rfl⟩ := (rule.1 y).mp read
      simpa [read,yes] using ih (op start (size x)) rule.2 n

theorem Count.product (get : Ty → Option Nat) (fs : Fields) :
    Count (fs.foldlM (fun a f => return a + (← get f.2)) 0) (∀ f ∈ fs, (get f.2).isSome)
      (Layout.product (fun t => (get t).getD 0) fs) :=
  fold (· + ·) fs 0 fun f _ => .of_read (get f.2)

theorem Count.variants (get : Ty → Option Nat) (vs : Variants) :
    Count (vs.foldlM (fun a arm => do
      let n ← arm.2.foldlM (fun w t => return w + (← get t)) 0
      return max a n) 0)
      (∀ arm ∈ vs, ∀ t ∈ arm.2, (get t).isSome) (largest (fun t => (get t).getD 0) vs) :=
  fold max vs 0 fun v _ => fold (· + ·) v.2 0 fun t _ => .of_read (get t)

theorem Count.known (h : x = some y) : Count x True y := by simp [Count,h,eq_comm]

theorem Count.folded {get : α → Option Nat} {size : α → Nat} (op : Nat → Nat → Nat)
    (xs : Array α) (h : ∀ x ∈ xs, get x = some (size x)) :
    xs.foldlM (fun a x => return op a (← get x)) 0 = some (xs.foldl (fun a x => op a (size x)) 0) :=
  (fold op xs 0 (fun x mem => known (h x mem)) _).mpr ⟨fun _ _ => trivial,rfl⟩

end ViveProofs.Surface.Layout
