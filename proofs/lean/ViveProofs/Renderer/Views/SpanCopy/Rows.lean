-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Operands
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Views.Relocate.Trace

/-! A scalar iteration reads from the current input heap,
    writes the byte to the destination and increments its cursor.
    Follow the actual labels including all intermediate jumps. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy
open Workers (WordVal)
open C.Views.Lanes (word)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Template w p} {s : Slots} {j : Job} {i : UInt64}

open Relocate (Sequence)
variable {b : UInt8} {m out : Heap} {n k : Nat}

private def frame (a : Template w p) (label : String) (s : Slots) (j : Job) (i : UInt64) (b : UInt8)
    (ed : Edits) (phase : Phase) (m out : Heap) : C.Views.Frame :=
  match phase with
  | .enter | .loading | .storing => ⟨label,board s j i b ed,m⟩
  | .ready => ⟨label,board s j i b ed,out⟩
  | .advanced => ⟨label,publish a ed s j i b,out⟩

private theorem move (h : At a s j (j.index k)) (span : Room j n) (lt_ : k < n) (visit_ : Visit j k m b out)
    (ok : Fits a ed) (step_ : C.Views.SpanCopy.Action a ph ed block ph' es dst) :
    let current := frame a l s j (j.index k) b ed ph m out
    block.eval w.vars current.slots current.heap =
      some (.running (frame a dst s j (j.index k) b es ph' m out)) := by
  have before_ := h.on ok b
  cases step_ with
  | jump => cases ph <;> rfl
  | below =>
    have cmp : C.Views.test (lookup w.vars (board s j (j.index k) b ed)) (below p) = some (decide (j.index k < j.limit)) :=
      condition ((asWord before_.value_).lt (asWord before_.stop))
    simp [frame,Block.eval,cmp,span.test lt_]
  | equal =>
    have cmp : C.Views.test (lookup w.vars (board s j (j.index k) b ed)) (equal p) = some (decide (j.index k = j.limit)) :=
      condition ((asWord before_.value_).equal (asWord before_.stop))
    have ne : j.index k ≠ j.limit := by have := span.test lt_; intro e; simp [e] at this
    simp [frame,Block.eval,cmp,ne]
  | address allow pos slot_ => rcases allow with rfl | rfl <;> exact moves h ok slot_ pos
  | sample pos act slot_ => exact takes h ok slot_ pos act (UInt64.lt_iff_toNat_lt.mpr (span.fits lt_ false)) visit_.read
  | store pos act byte_ => exact saves h ok pos act byte_ (UInt64.lt_iff_toNat_lt.mpr (span.fits lt_ true)) visit_.write
  | step =>
    have inc_ : value (lookup w.vars (board s j (j.index k) b ed)) (inc p) = some (j.index k+1) :=
      integer (CountedLoop.increased before_.value_)
    simp [frame,Block.eval,inc_,Paint.storeSlot a.positions.1 before_.idx]

private theorem pathway (h : At a s j (j.index k)) (span : Room j n) (lt_ : k < n) (visit_ : Visit j k m b out)
    (path_ : Path a final l ph ed len) (ok : Fits a ed) :
    Sequence w len (frame a l s j (j.index k) b ed ph m out)
      ⟨p.fallback,publish a final s j (j.index k) b,out⟩ := by
  induction path_ with
  | done => exact .stop
  | @more l _ ph _ _ _ _ _ hit row tail_ ih =>
    refine .next ?_ (by cases row <;> rfl) (move h span lt_ visit_ ok row) (ih ?_)
    · cases ph <;> exact hit
    · cases row with
      | address _ _ at_ | sample _ _ at_ => exact ok.add at_
      | _ => exact ok

abbrev Tour (w : Worker) (p : Plan) (s : Slots) (m : Heap) (n : Nat) (t : Slots) (out : Heap) :=
  Sequence w n ⟨p.fallback,s,m⟩ ⟨p.fallback,t,out⟩

theorem once (c : Shape w p) (h : At c.slots s j (j.index k)) (span : Room j n) (lt_ : k < n) (visit_ : Visit j k m b out) :
    Tour w p s m c.length (publish c.slots c.edits s j (j.index k) b) out :=
  pathway h span lt_ visit_ c.path (.empty _)

theorem edits (c : Shape w p) : Fits c.slots c.edits := valid c.path (.empty _)

theorem positive (c : Shape w p) : 0 < c.length := by
  have path_ := c.path
  generalize c.length = n at path_ ⊢
  cases path_; omega

theorem head (c : Shape w p) : C.Views.Program.advance find w ⟨p.fallback,s,m⟩ stack =
    C.Views.Program.ordinary find w ⟨p.fallback,s,m⟩ stack := by
  have path_ := c.path
  generalize c.length = n at path_
  cases path_ with
  | more hit op _ => rw [C.Views.Program.advance,hit]; cases op <;> rfl

end ViveProofs.Renderer.Views.SpanCopy
