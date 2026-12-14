-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.State
import ViveProofs.Renderer.Views.Lanes.Passage

/-! A skipped byte differs from the search word or satisfies
    a byte-local predicate. Either justifies its scalar branches. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s : Slots} {i end_ key : UInt64} {a : Descriptor}

variable {k : Shape w p} {x : UInt8}
variable (h : At k s a i end_ key)
include h

theorem chosen (pass : p.query.permit key x = some true) : Lanes.Chosen k.toLayout s i x (chooses p) := by
  rintro _ _ _ ⟨rfl,yes⟩
  have val_ : readWord (temp k s x) k.pos.last = some x.toUInt64 := h.toAt.lastPut x 0
  rcases yes with ⟨needle,rfl,same⟩ | test_
  · have no : (x.toUInt64 == key) = false := by simpa [Query.permit,needle] using pass
    have sample := asWord (cell k.valid.2.1 val_)
    have seek := asWord (h.keep x).argument
    rcases same with rfl | rfl
    · exact (condition (sample.equal seek)).trans (congrArg some no)
    · exact (condition (seek.equal sample)).trans (congrArg some (BEq.comm.trans no))
  · exact Lanes.accepted (k:=k.toLayout) val_ test_ (h.possible pass)

end ViveProofs.Renderer.Views.Seeking
