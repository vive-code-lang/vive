-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Client

/-! A provider that directly returns the boolean from a single callback and passes the address of its own result observes exactly that invocation’s optional word. The proof handles both initialized success and untouched refusal. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library.BorrowedCallback (Kind Packet returns)

def forward (k : Kind) (packet : Packet k) : Script (Data Pointer) := .call (inputs k packet) none .done

variable {l : Port k u sym s t} (enough : Enough u n) (valid : Bounded k packet) (cb : Host Pointer)
variable (one : cb sym [] = some (forward k packet).encode)

include enough valid one in
theorem Handler.forwarded (h : Handler l) (bias : UInt64) :
    let result_ := returns bias k packet
    Callback.invoke u s.worker cb (machine u n) bias [] none =
      some ⟨[⟨inputs k packet,bias,response result_,bias⟩],bias,report none result_⟩ := by
  have empty_ : Callback.Fits s.inputs ([] : List (Data Pointer)) := by simp [Callback.Fits,l.linked.owner]
  have reply_ := h.returned enough packet valid bias
  have allowed_ : Allowed t.inputs l.image.signature.exceptional (machine u n t.worker) (forward k packet) bias := by
    refine ⟨l.operands _,?_⟩
    intro r s hr
    rw [reply_] at hr
    cases hr
    exact ⟨fun no => (ordinary no).elim,fun _ _ _ => True.intro⟩
  rw [l.image.invoke (forward k packet) (machine u n) cb empty_ one allowed_]
  dsimp only
  simp only [forward,Callback.dialogue,reply_,Bind.bind,Option.bind]
  cases returns bias k packet <;> rfl

include enough valid one in
theorem Client.forwarded (h : Client l name) (bias : UInt64) :
    Borrowed.run u n cb name (l.names.entry k) bias = some (answer s.worker bias (returns bias k packet)) :=
  h.reply enough _ _ (l.replied (h.callback.forwarded enough valid cb one bias))

end Vive.C.Callback.Borrowed
