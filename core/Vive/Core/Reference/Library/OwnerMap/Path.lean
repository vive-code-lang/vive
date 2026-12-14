-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! Charge a structural comparison only when the cached digest agrees.
    Both a resident query and an equivalent byte view follow this path. -/
namespace Vive.Core.Reference.Library.OwnerMap.Path
open Adapter ContentKey
variable {K : Type} [ContentKey K] {t : Table K} {k : K}

def fee (k : K) (price : Nat) (y : Pair K) := if digest y.key=digest k then price+12 else 6
def spent (t : Table K) (k : K) (price i : Nat) := 6*i+(price+6)*t.collisions k i

private theorem increment (price : Nat) (row : t.at? ((t.search k).pos i)=some y) :
    spent t k price (i+1) = spent t k price i + fee k price y := by
  unfold spent fee
  rw [Table.collisions,row]
  by_cases h : digest y.key=digest k <;> simp only [h,ite_true,ite_false,Nat.mul_succ,Nat.add_zero] <;> omega

theorem walk {go : Nat → Nat → Prop} (v : t.Valid) (price : Nat)
    (advance : ∀ i y, t.at? i=some y → ¬same y.key k → ∀ n, go n (WordMap.next t.width i) → go (n+fee k price y) i)
    (stop : go n (t.search k).cursor) :
    go (n+spent t k price (t.search k).depth) (home t.width k) := by
  let s := t.search k
  have back (i : Nat) (inside : i≤s.depth) (m : Nat) (rest : go m (s.pos i)) :
      go (m+spent t k price i) (s.pos 0) := by
    induction i generalizing m with
    | zero => exact rest
    | succ i ih =>
      have lt : i<s.depth := by omega
      obtain ⟨y,found,no⟩ := MapProbe.Search.before lt
      have row : t.at? (s.pos i)=some y := found
      rw [←(v.search k).advance lt] at rest
      have next := advance _ _ row (Bool.eq_false_iff.mp no) _ rest
      rw [increment price row,show m+(spent t k price i+fee k price y)=m+fee k price y+spent t k price i by omega]
      exact ih (by omega) _ next
  have run_ := back s.depth (Nat.le_refl _) n stop
  rw [(v.search k).start] at run_
  exact run_

def budget (h e : Cost) (fixed : Nat) : Cost := ⟨h.fixed+e.fixed+fixed,max (h.rate+e.rate) (e.fixed+6)⟩

theorem bound (h e : Cost) (fixed n d misses : Nat) :
    h.bound n + e.bound n + fixed + (6*d+(e.bound n+6)*misses) ≤
      (budget h e fixed).bound (n+d+(1+n)*misses) := by
  let r := (budget h e fixed).rate
  have key : h.rate+e.rate≤r := Nat.le_max_left ..
  have flat : e.fixed+6≤r := Nat.le_max_right ..
  have words := Nat.mul_le_mul_right n key
  have buckets := Nat.mul_le_mul_right d (show 6≤r by omega)
  have each : e.bound n+6≤r*(1+n) := by
    simp only [Cost.bound,Nat.mul_add,Nat.mul_one,Nat.add_mul] at *
    omega
  have collisions := Nat.mul_le_mul_right misses each
  change _ ≤ h.fixed+e.fixed+fixed+r*(n+d+(1+n)*misses)
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_mul,Cost.bound] at *
  omega

end Vive.Core.Reference.Library.OwnerMap.Path
