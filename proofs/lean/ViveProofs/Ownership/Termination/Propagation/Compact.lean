-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Paths

/-!
# Sharing identical continuations

Different policy decisions can converge to the same
observable call return. The solver checks equality of
the target and its partial store before retaining one
continuation for both. A failed comparison preserves
both obligations.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

abbrev Equal (α : Type) := (a b : α) → Option (PLift (a = b))

private def lists (eq : Equal α) : Equal (List α)
  | [],[] => some ⟨rfl⟩
  | a::xs,b::ys => do
    let ⟨head⟩ ← eq a b
    let ⟨rest⟩ ← lists eq xs ys
    return ⟨by rw [head,rest]⟩
  | _,_ => none

private def arrays (eq : Equal α) : Equal (Array α) := fun x y => do
  let ⟨h⟩ ← lists eq x.toList y.toList
  return ⟨by simpa using congrArg List.toArray h⟩

def matchFact : Nat → Equal Fact
  | _,.any,.any | _,.live,.live | _,.vacant,.vacant | _,.wordAny,.wordAny => some ⟨rfl⟩
  | _,.word a,.word b => if e : a = b then some ⟨by rw [e]⟩ else none
  | n+1,.group kind xs,.group other ys => do
    if h : kind = other then
      let ⟨children⟩ ← arrays (matchFact n) xs ys
      return ⟨by rw [h,children]⟩
    none
  | _,_,_ => none

def matchStore : Equal Store := arrays (matchFact 32)

structure Cover (xs : List α) where
  kept : List α
  all : ∀ x ∈ xs, x ∈ kept

def seen? (eq : Equal α) (a : α) : (xs : List α) → Option (PLift (a ∈ xs))
  | [] => none
  | b :: xs => do
    if let some ⟨same⟩ := eq a b then return ⟨List.mem_cons.mpr (.inl same)⟩
    let ⟨mem⟩ ← seen? eq a xs
    return ⟨List.mem_cons.mpr (.inr mem)⟩

def reduce (eq : Equal α) : (xs : List α) → Cover xs
  | [] => ⟨[],by simp⟩
  | a::xs =>
    let res := reduce eq xs
    match seen? eq a res.kept with
    | none => ⟨a::res.kept,by
        intro x h
        rcases List.mem_cons.mp h with rfl | mem
        · exact List.mem_cons_self
        · exact List.mem_cons.mpr (.inr (res.all x mem))⟩
    | some ⟨mem⟩ => ⟨res.kept,by
        intro x h
        rcases List.mem_cons.mp h with rfl | k
        · exact mem
        · exact res.all x k⟩

def samePair [DecidableEq α] : Equal (α × Store) := fun (a,x) (b,y) => do
  if h : a = b then
    let ⟨slots⟩ ← matchStore x y
    return ⟨by rw [h,slots]⟩
  none

def Branch.compact (b : Branch g q pc s) : Branch g q pc s :=
  let r := reduce samePair b.moves
  { b with
    moves := r.kept
    step := by
      intro _ _ _ fit turn
      obtain ⟨x,hit,ok⟩ := b.step fit turn
      exact ⟨x,r.all _ hit,ok⟩ }

def Summary.compact (s : Summary g q pc fs) : Summary g q pc fs :=
  let r := reduce samePair s.replies
  ⟨r.kept,Concludes.more s.ok r.all⟩

end ViveProofs.Ownership.Termination.Propagation
