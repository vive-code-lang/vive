-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Bounds
import ViveProofs.Renderer.Views.Region.Memory

/-!
# The exact domain of the guarded stream reads

Logical byte views encode the descriptors supplied to the worker.
Admission checks each incoming operand bound and either finds the
loop empty or covers the final complete element of every stream.
The per-iteration lemma supplies the ordered representation words
on either host byte order.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region
open IEEE.Ambient.Reduction (track)

structure Inputs (d : Data) (args : Args) (views : Nat → ByteView) (m : Memory) : Prop where
  heap : args.heap = m.regions
  same : ∀ r ∈ d.samples, Encodes (args.views r.stream) (views r.stream)
  live : ∀ r ∈ d.samples, Backed m (views r.stream)

def lanes (d : Data) (values : Nat → UInt64) (views : Nat → ByteView) (m : Memory) (index : Nat) :=
  d.samples.map fun r => (views r.stream).wordAt m (IEEE.Ambient.Reduction.position r.shift values index * bytes d.p) (layout d.p r.big)

def words (d : Data) (values : Nat → UInt64) (views : Nat → ByteView) (m : Memory) (index : Nat) :=
  lanes d values views m index ++ d.constants values

variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory}
variable (matches_ : k.Agrees) (supplied : Inputs k.data args views m)

include matches_ in
theorem linear : Linear k.shape := by
  intro stream called
  rw [matches_.2.2] at called
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp called
  exact ⟨rfl,(size _).2⟩

include matches_ supplied in
theorem admitted :
    k.shape.admits args ↔
      (∀ c ∈ k.shape.tests, c.1.eval args.values ≤ c.2) ∧
      ((args.values k.data.limit).toNat ≤ (k.data.initial.eval args.values).toNat ∨
        ∀ r ∈ k.data.samples, endOf r.shift args.values (k.data.initial.eval args.values) (args.values k.data.limit) * bytes k.data.p ≤ (views r.stream).length) := by
  rw [Shape.admits,ready_iff (linear matches_),matches_.1,matches_.2.1,matches_.2.2]
  simp only [List.forall_mem_map,Sample.guardFor,Window.linear,(size _).1]
  constructor
  · rintro ⟨ok,h|h⟩
    · exact ⟨ok,.inl h⟩
    · exact ⟨ok,.inr (fun r hr => by rw [← (supplied.same r hr).length]; exact h r hr)⟩
  · rintro ⟨ok,h|h⟩
    · exact ⟨ok,.inl h⟩
    · exact ⟨ok,.inr (fun r hr => by rw [(supplied.same r hr).length]; exact h r hr)⟩

variable (ok : k.shape.admits args) {i : UInt64} (lower : k.data.initial.eval args.values ≤ i) (upper : i < args.values k.data.limit)

include matches_ supplied ok lower upper in
theorem every_read (r : Sample) (fetch : r ∈ k.data.samples) :
    (track r.shift args.values i).toNat * bytes k.data.p + bytes k.data.p ≤ (views r.stream).length := by
  have test : r.guardFor k.data.p ∈ k.shape.streams := by rw [matches_.2.2]; exact List.mem_map.mpr ⟨r,fetch,rfl⟩
  have lo : k.shape.start.eval args.values ≤ i := by rwa [matches_.1]
  have hi : i < args.values k.shape.stop := by rwa [matches_.2.1]
  have bound := (traversal (linear matches_) ok test lo hi).2.1
  simpa only [Sample.guardFor,Window.linear,(size _).1,(supplied.same r fetch).length] using bound

theorem point_eq (t : Option IEEE.Ambient.Reduction.Translation) (values : Nat → UInt64) (j : UInt64) :
    IEEE.Ambient.Reduction.position t values j.toNat = (track t values j).toNat := by
  cases t <;> simp [track,IEEE.Ambient.Reduction.position]

private theorem reads {f : α → Option β} {g : α → β} (xs : List α)
    (read : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have first := read x (by simp)
    have last := ih (fun y h => read y (.tail x h))
    simp [List.mapM_cons,first,last]

include matches_ supplied ok lower upper in
private theorem loaded : k.data.loaded ⟨some big,true⟩ args i = some (lanes k.data args.values views m i.toNat) := by
  refine reads _ fun r h => ?_
  rw [point_eq]
  exact sampled supplied.heap (supplied.same r h) (supplied.live r h) (every_read matches_ supplied ok lower upper r h)

include matches_ supplied ok lower upper in
theorem elements : k.data.elements ⟨some big,true⟩ args i = some (words k.data args.values views m i.toNat) := by
  rw [Data.elements,loaded matches_ supplied ok lower upper]
  rfl

end ViveProofs.Renderer.Views.Region
