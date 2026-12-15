-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Transfer
import ViveProofs.Renderer.Views.Mapping.Publish

/-! If the guard selects a direct transfer, every scalar call
    succeeds at the same cost. Follow its residual labels to
    publication while accumulating the full transfer receipt. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory} {i : Nat} {t : Locals} {f : Faster}
variable (c : Check find w p) (a : Inputs w s p j) (start : Closed w s) (b : Bounds p j src dst)
variable (sel : Selected c.method j f) (apart : Separated p src dst) (allow : bounded p j.cap) (host : C.ByteIO.Host)

def fee (c : Check find w p) (j : Job) := c.method.cost j

include b sel in
private theorem each (span : Window j src dst m) (more : i < j.size p) :
    elem c host j m i = ⟨fee c j,some (true,⟨(updated f.op p j src dst m i).regions,some (unedited (valueOf f.op p j src m i) j.cap)⟩)⟩ := by
  have small : fits p.binding.maximum (resultWord f.op j.cap (wordAt p src m i)) := below (boundWord (Core.CopyBytes.value_fits ..)) sel.shape.2.2.2.1
  unfold elem Method.element
  rw [input b span more]
  simp only []
  rw [sel.call (wordAt p src m i)]
  simp [Timed.bind,Plan.commit,Timed.charge,unedited,small,output b span more,updated,valueOf,fee,Method.cost]

def final_ (heap : Heap) : Bool × Payload := (true,⟨heap,none⟩)

include c a start b sel apart allow in
theorem bulk (n : Nat) (len : i+n = j.size p) (span : Window j src dst m) (at_ : Cursor p t i) :
    ∃ heap out, Progress f.op host p j i n m.regions heap ∧
      Passage find Packed.portable (n*fee c j+3) (running p w s ks t m.regions) out ∧
      Published w ks (p.complete j w s (final_ heap)) out := by
  induction n generalizing i m t with
  | zero =>
    rw [Nat.add_zero] at len
    rw [len] at at_
    have r := success (ks:=ks) c a t start (at_.done b) (st:=⟨m.regions,none⟩) (by intro _ h; contradiction)
    obtain ⟨out,d,done⟩ := r
    exact ⟨_,out,.empty,by simpa using d,done⟩
  | succ n ih =>
    have more : i < j.size p := by omega
    obtain ⟨next,pass,after_⟩ := iteration (ks:=ks) c a b span at_ more allow host
    rw [each c b sel host span more] at pass after_
    cases after_ with
    | success win cursor_ eq _ =>
      obtain ⟨heap,out,memory,path,post⟩ := ih (by omega) win cursor_
      change (updated f.op p j src dst m i).regions = _ at eq
      rw [←eq] at memory
      refine ⟨heap,out,Progress.step (sel.shared a span) sel.lane sel.shape.2.2.1 (separated sel apart) b span more memory,?_,post⟩
      rw [Nat.succ_mul,Nat.add_right_comm]
      exact pass.then_ path

end ViveProofs.Renderer.Views.Mapping
