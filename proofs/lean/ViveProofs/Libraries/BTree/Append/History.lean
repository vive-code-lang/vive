-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Emit

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

/-- The two counters describe consumed ranks, including collisions.
    A prefetched pair stays outside this prefix until emitted. -/
structure Progress (t : Trees) (i j : Nat) (dst : Dense) : Prop where
  order : dst.projection = t.a.projection
  space : t.a.n+t.b.n ≤ dst.cells.size
  left : i ≤ t.a.n
  right : j ≤ t.b.n
  bound : dst.n ≤ i+j
  later : ∀ k, k < dst.n → Ahead t i j (dst.key k)

namespace Progress

variable {dst : Dense} (h : Progress t i j dst) (e : Emit t i j l r key val old)
include h e

theorem can : dst.CanPush key := by
  have := e.grow h.left h.right
  have := h.space
  have := h.bound
  exact ⟨by omega,h.order.symm ▸ e.valid,fun k lt => h.order.symm ▸ e.prior (h.later k lt)⟩

theorem step (ok : dst.CanPush key) : Progress t l r (dst.push key val ok) := by
  obtain ⟨first,left,last,right,more⟩ := e.grow h.left h.right
  have := h.bound
  refine ⟨h.order,by simpa [Dense.push] using h.space,left,right,by change dst.n+1 ≤ l+r;omega,?_⟩
  intro k low
  change k < dst.n+1 at low
  change Ahead t l r (if k=dst.n then key else dst.key k)
  split
  · exact e.ahead
  exact (h.later k (by omega)).move first last

end Progress

/-- A tie releases exactly the left pair at this point in the
    ordered merge. Otherwise the reference memory is unchanged. -/
inductive History (t : Trees) (dst : Dense) (start : Memory) : Nat → Nat → Dense → Memory → Prop where
  | nil (empty : dst.n=0) (order : dst.projection = t.a.projection) (space : t.a.n+t.b.n ≤ dst.cells.size) :
      History t dst start 0 0 dst start
  | step (prior : History t dst start i j out mem) (e : Emit t i j l r key val old) (ok : out.CanPush key) :
      History t dst start l r (out.push key val ok) (disposed old mem)

theorem History.progress (h : History t dst start i j out m) : Progress t i j out := by
  induction h with
  | nil zero order space => exact ⟨order,space,by omega,by omega,by omega,by omega⟩
  | step _ e ok ih => exact ih.step e ok

theorem History.width (h : History t dst start i j out m) : out.cells.size = dst.cells.size := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => simpa [Dense.push] using ih

end ViveProofs.Libraries.BTree.Append
