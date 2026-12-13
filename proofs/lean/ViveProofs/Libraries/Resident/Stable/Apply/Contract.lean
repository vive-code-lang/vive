-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Walk
import ViveProofs.Libraries.Resident.Stable.Model.Order

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

def fields (cap : Nat) (xs : Storage) (first count : UInt64) (id_ : Nat) (plan : Table) : Slots :=
  #[some (.buffer cap xs),word first,word count,some (.owner id_ plan),word count]

private theorem fields_eq (w : Window) : args w data id_ plan = fields w.cap data w.first w.count id_ plan := by
  unfold args reg Window.n fields
  rw [show w.count.toNat.toUInt64 = w.count from UInt64.ofNat_toNat]
  rfl

structure Applied (xs ys : Storage) (plan output : Table) (first n : Nat) : Prop where
  size : ys.size = xs.size
  edits : Edits first (first+n) (contents xs) (contents ys)
  each : ∀ i, i < n → contents ys (i+first) = contents xs (index plan i+first)
  preserved : Preserved n plan output
  fixed : Fixed (index output) n

theorem Applied.stable (r : Applied xs ys plan output first n) (valid : Plan n (index plan))
    (sorted : Sorted (original ord (shift (contents xs) first)) (index plan) n) :
    Ordered ord (shift (contents xs) first) (shift (contents ys) first) (index plan) n :=
  Ordered.of_indices valid sorted r.each

/-- Execute a destination-to-source permutation on a resident window.
    The worker exchanges whole residents by position.
    Its fuel bound includes the nested exchange calls. -/
theorem correct (c : Certificate p q) (xs : Storage) (plan : Table) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (length_ : count.toNat ≤ plan.size) (valid : Plan count.toNat (index plan)) :
    ∃ ys output, Returns p pol (3 + 19*count.toNat) (Machine.frame q (fields cap xs first count id_ plan)) m
        true (fields cap ys first count id_ output) m ∧ Applied xs ys plan output first.toNat count.toNat := by
  let any : Order Value := ⟨fun _ _ => True,fun _ => True.intro,fun _ _ => True.intro⟩
  let w : Window := ⟨xs,cap,first,count,default,inside,addressable,fun _ => True,any,False⟩
  obtain ⟨ys,ts,run_,out⟩ := worker c (id_ := id_) (pol := pol) (m := m) xs plan
    (w.valid (fun _ _ => True.intro)) length_ valid
  simp only [fields_eq] at run_
  exact ⟨ys,ts,run_,out.valid.size,w.whole out.valid out.moves,out.order,out.preserved,out.fixed⟩

end Apply

end ViveProofs.Libraries.Resident.Stable
