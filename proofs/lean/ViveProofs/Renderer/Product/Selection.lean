-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WordProducts
import ViveProofs.Renderer.Product.Wide

/-! Recover the two Core sites from the successful production selector.
The second instruction can use the opposite operand order. -/
namespace ViveProofs.Renderer.Product
open Vive.Core Reference
variable {q : CheckedProc} {first second : Bin} {pair : WordProducts.Pair}
variable {dst other next : Nat} {x y l r : Arg}

inductive Order : Bin → Bin → Nat → Nat → Nat → Nat → Prop where
  | high : Order .mulHi .mul hi lo hi lo
  | low : Order .mul .mulHi lo hi hi lo

abbrev Inputs (dst : Nat) (x y l r : Arg) :=
  l ≠ .reg dst ∧ r ≠ .reg dst ∧ ((x = l ∧ y = r) ∨ (x = r ∧ y = l))

theorem selected (found : WordProducts.followedBy? q first dst x y next = some pair) :
    ∃ second other l r fail, q.code[next]? = some (.step (.bin second other l r) pair.finish fail) ∧
      Order first second dst other pair.high pair.low ∧ dst ≠ other ∧ Inputs dst x y l r := by
  unfold WordProducts.followedBy? at found
  split at found <;> try contradiction
  all_goals
    simp only [bind,Option.bind,pure] at found
    cases hit : q.code[next]? <;> simp only [hit] at found <;> try contradiction
    split at found
    · rename_i op j l r k fail
      cases op <;> simp [guard] at found
      by_cases sep : (dst ≠ j ∧ l ≠ .reg dst) ∧ r ≠ .reg dst <;> simp only [sep,↓reduceIte] at found <;> try contradiction
      by_cases same : (x = l ∧ y = r) ∨ (x = r ∧ y = l) <;> simp only [same,↓reduceIte] at found <;> try contradiction
      cases found
      exact ⟨_,_,_,_,_,rfl,by constructor,sep.1.1,sep.1.2,sep.2,same⟩
    · contradiction

abbrev write (s : Slots) (i : Nat) (v : UInt64) := s.set! i (some (.word v))
abbrev results (s : Slots) (pair : WordProducts.Pair) (a b : UInt64) :=
  write (write s pair.high (upper a b)) pair.low (a*b)

theorem Order.writes (order : Order first second dst other hi lo) (apart : dst ≠ other) :
    write (write s dst (first.eval a b)) other (second.eval a b) =
      write (write s hi (upper a b)) lo (a*b) := by
  cases order
  · rfl
  · simp only [write,Array.set!_eq_setIfInBounds]
    exact Array.setIfInBounds_comm _ _ apart

private theorem Order.swapped (order : Order first second dst other hi lo) : second.eval b a = second.eval a b := by
  cases order
  · exact UInt64.mul_comm ..
  · change upper b a = upper a b
    apply UInt64.toNat_inj.mp
    rw [quotient,quotient]
    simp only [amount,Nat.mul_comm]

private theorem unchanged (apart : x ≠ .reg dst) : readArg (write s dst v) x = readArg s x := by
  cases x with
  | lit _ => rfl
  | reg j =>
    have ne : dst ≠ j := fun h => apart (by rw [h])
    simp [readArg,liveAt,write,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]

theorem Inputs.values (olds : Inputs dst x y l r) (order : Order first second dst other hi lo)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    ∃ u w, readArg (write s dst v) l = .ok u ∧ readArg (write s dst v) r = .ok w ∧ second.eval u w = second.eval a b := by
  rw [unchanged olds.1,unchanged olds.2.1]
  rcases olds.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,left,right,rfl⟩
  · exact ⟨_,_,right,left,order.swapped⟩

end ViveProofs.Renderer.Product
