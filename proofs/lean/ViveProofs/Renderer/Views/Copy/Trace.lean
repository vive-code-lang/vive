-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Backing
import ViveProofs.Renderer.Views.Copy.Rows

/-! One residual iteration takes fourteen worker transitions,
    including the helper's return. Composing these passages gives
    the exact cost, final bytes, counters and scratch values. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Program (Passage Saved Resolver)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s j) (t : Locals)
variable {i : UInt64} {m h : Heap} {b : UInt8}

def Locals.after (t : Locals) (pos : UInt64) : Option UInt8 → Locals
  | none => {t with read := pos,written := pos}
  | some b => ⟨pos,pos,atom b.toUInt64,atom b.toUInt64,t.capture⟩

@[simp] theorem read_after : (t.after pos last).read = pos := by cases last <;> rfl
@[simp] theorem written_after : (t.after pos last).written = pos := by cases last <;> rfl

@[simp] theorem cap_after : (t.after pos last).capture = t.capture := by cases last <;> rfl

include a in
private theorem fetchByte (x : Locals) (load : j.input.load? m x.read = some b) :
    Steps c s ks 5 1 x m 6 ⟨x.read+1,x.written,atom b.toUInt64,atom b.toUInt64,x.capture⟩ m := by
  let clear_ := {x with sample := atom 0}
  let read_ := {clear_ with element := atom b.toUInt64}
  let keep := {read_ with sample := atom b.toUInt64}
  exact (clear c a x).then_ <| ((readByte c a clear_ load).then_ <|
    ((retain c a read_ (.inl rfl) rfl).then_ <|
    (captureElement c a read_ rfl).then_ (advanceRead c a keep)))

include a in
private theorem commitByte (x : Locals) (element : x.element = atom b.toUInt64) (sample : x.sample = atom b.toUInt64)
    (store : j.output.store? m x.written b = some h) :
    Steps c s ks 8 6 x m 0 {x with written := x.written+1} h := by
  exact (identity c a sample).then_ <| (resume c x).then_ <|
    (retain c a x (.inr rfl) element).then_ <| (narrow c a x element).then_ <|
    (writeByte c a x store element).then_ <| (advanceWritten c a x).then_ (backedge c _)

include a in
theorem iteration (more : i.toNat < j.count.toNat) (read : j.input.load? m i = some b) (write : j.output.store? m i b = some h) :
    Steps c s ks 14 0 (t.after i prev) m 0 (t.after (i+1) (some b)) h := by
  let x := t.after i prev
  let y : Locals := ⟨i+1,i,atom b.toUInt64,atom b.toUInt64,t.capture⟩
  have head : Steps c s ks 1 0 x m 1 x m := by simpa [x,more] using decideNext c a x
  have grab : Steps c s ks 5 1 x m 6 y m := by
    have seen : j.input.load? m x.read = some b := by simpa [x] using read
    simpa only [x,read_after,written_after,cap_after,y] using fetchByte c a x seen
  exact head.then_ <| grab.then_ (commitByte c a y rfl rfl write)

include a in
theorem trace (st : Payload) (ready : Holds j st.heap) (k : Nat) (left : i.toNat+k = j.count.toNat) :
    ∃ out, j.bytes i k st = some out ∧
      Steps c s ks (k*14+1) 0 (t.after i st.last) st.heap 13 (t.after j.count out.last) out.heap := by
  induction k generalizing i st with
  | zero =>
    have eq : i = j.count := UInt64.toNat_inj.mp left
    subst i
    exact ⟨st,rfl,by simpa using decideNext c a (t.after j.count st.last)⟩
  | succ n ih =>
    have lt : i.toNat < j.count.toNat := by omega
    obtain ⟨b,h,rb,wb,kept⟩ := ready.next lt
    have increment : (i+1).toNat = i.toNat+1 := by
      simp only [UInt64.toNat_add,UInt64.toNat_one]
      apply Nat.mod_eq_of_lt
      exact Nat.lt_of_le_of_lt lt (UInt64.toNat_lt _)
    obtain ⟨out,after,pass⟩ := ih (i:=i+1) ⟨h,some b⟩ kept (by rw [increment]; omega)
    refine ⟨out,by simp [Job.bytes,rb,wb,after],?_⟩
    rw [show (n+1)*14+1 = (n*14+1)+14 by omega]
    exact (iteration c a t lt rb wb).then_ pass

end ViveProofs.Renderer.Views.ByteCopy
