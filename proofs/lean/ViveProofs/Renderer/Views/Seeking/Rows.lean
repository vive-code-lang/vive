-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.State
import ViveProofs.Renderer.Views.Lanes.Passage

/-! Replay the scalar branch from a word comparison or a
    predicate on the byte. Only a word comparison can exit directly. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s : Slots} {i end_ key : UInt64} {a : Descriptor}

variable {k : Shape w p} {x : UInt8}
variable (h : At k s a i end_ key)
include h

private theorem sampled : readWord (temp k s x) k.pos.last = some x.toUInt64 :=
  h.toAt.lastPut x 0

private theorem testKey (eq : (x.toUInt64 == key) = dir) (same : e = equalKey p ∨ e = keyEqual p) :
    C.Views.test (lookup w.vars (temp k s x)) e = some dir := by
  have sample := asWord (cell k.valid.2.1 (sampled h (x:=x)))
  have seek := asWord (h.keep x).argument
  rcases same with rfl | rfl
  · exact (condition (sample.equal seek)).trans (congrArg some eq)
  · exact (condition (seek.equal sample)).trans (congrArg some (BEq.comm.trans eq))

theorem chosen (ok : p.query.permit key x = some true) : Lanes.Chosen k.toLayout s i x (chooses p) := by
  rintro _ _ dir ⟨rfl,⟨truth,test_⟩ | local_⟩
  · apply testKey h (same:=test_)
    cases q : p.query <;> simp [q,Query.equality?] at truth
    all_goals subst dir; simpa [q,Query.permit] using ok
  · exact Lanes.accepted (k:=k.toLayout) (sampled h) local_ (h.possible ok)

theorem missed (neq : x.toUInt64 ≠ key) : Lanes.Chosen k.toLayout s i x (misses p) := by
  rintro _ _ _ ⟨rfl,rfl,same⟩
  exact testKey h (by simp [neq]) same

end ViveProofs.Renderer.Views.Seeking
