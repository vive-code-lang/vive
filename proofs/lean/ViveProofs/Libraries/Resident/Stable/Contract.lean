-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Capture

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

open FrameOccupancy.Composition

theorem Scratch.Path.capacity (route : Scratch.Path) (m : Memory) : (route.after m).held = m.held := by
  cases route <;> rfl

theorem Scratch.Path.small_allocation (route : Scratch.Path) (small : n ≤ 16) (possible : route.possible m pol n) :
    route.after m = m := by
  cases route <;> first | rfl | (have := possible.1; omega)

theorem Scratch.Path.granted {route : Scratch.Path} (ok : route.possible m pol n)
    (large : 16 < n) (enabled : Scratch.permits pol m n) (next : Scratch.permits pol (Scratch.grant m n) n) :
    route.fallback = false := by
  cases route with
  | direct | planned _ => rfl
  | small => change n ≤ 16 at ok; omega
  | firstRefusal => exact (ok.2 enabled).elim
  | secondRefusal => exact (ok.2.2 next).elim

theorem Sorting.Outcome.intact (post : Sorting.Outcome w pol m ys false after) (large : 16 < w.n)
    (enabled : Scratch.permits pol m w.n) (next : Scratch.permits pol (Scratch.grant m w.n) w.n) : ys = w.initial := by
  obtain ⟨path,possible,_,earlier⟩ := post.scratch
  have no := Scratch.Path.granted possible large enabled next
  rcases earlier rfl with used | same
  · rw [no] at used; contradiction
  · exact same

theorem byOrder (g : PolicyWorker p q) (w : Window) (valid : w.Valid w.initial)
    (callbacks : Sorting.Policies g.implementation w) :
    ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (w.childArgs w.initial)) m ok (w.childArgs ys) after ∧
      Sorting.Outcome w pol m ys ok after :=
  Sorting.worker g.implementation valid callbacks.enough

structure Reordered (ord : Order Value) (xs ys : Storage) (first count : Nat) : Prop where
  size : ys.size = xs.size
  edits : Edits first (first+count) (contents xs) (contents ys)
  stable : SortedStable ord (shift (contents xs) first) (shift (contents ys) first) count

/-- The public natural stable sort terminates successfully under every
    allocation policy. Each selected element has its declared shape;
    the keys have representable owner lengths. -/
theorem NaturalWorker.correct [Resources] (g : NaturalWorker rs p q) (cap : Nat) (xs : Storage) (first count : UInt64)
    (inside : first.toNat + count.toNat ≤ xs.size) (addressable : first.toNat + count.toNat ≤ UInt64.size)
    (typed : ∀ i, i < count.toNat → Shaped rs (layout rs g.ty) (contents xs (i+first.toNat)))
    (sizes : ∀ i, i < count.toNat → g.implementation.plan.Sized (contents xs (i+first.toNat))) :
    ∃ fuel ys after, Returns p pol fuel (Machine.frame q (Natural.fields cap xs first count)) m true
      (Natural.fields cap ys first count) after ∧ Reordered g.implementation.plan.order xs ys first.toNat count.toNat ∧
      ∃ path : Scratch.Path, path.possible m pol count.toNat ∧ after = path.after m := by
  let d := g.implementation
  obtain ⟨fuel,ys,after,ran,result⟩ := d.run cap first count inside addressable
    (fun i h => d.declared.ready (typed i h) (sizes i h))
  simp only [Natural.arguments] at ran
  obtain ⟨path,possible,mem,_⟩ := result.scratch
  exact ⟨fuel,ys,after,ran,⟨result.valid.size,Window.whole result.valid result.motion.edits.moves,
    result.motion.stable (result.sorted rfl).all⟩,path,possible,mem⟩

end ViveProofs.Libraries.Resident.Stable
