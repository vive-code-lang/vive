-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader

namespace Vive.Core.Reference.Library.Adapter

/-- Match a drop to the object and exact change of memory it represents. -/
@[inline] def Template.release? [DecidableEq V] {e : World I W V} (s : Template W V)
    (object : V) (start stop : Nat)
    (released : ∀ x, release ((e x).object object) ((e x).memory start)=(e x).memory stop) :
    Option (Effect e (.drop i) s m) :=
  if h : s.object? i=some object ∧ m=start then
    some ⟨true,s.set! i .vacant,stop,fun x=>by
      dsimp only
      simp only [runOp,(e x).held h.1,Env.put,Env.value,h.2,released,bind,Except.bind,pure,Except.pure]⟩
  else none

/-- Length reads depend only on the value in the selected slot. -/
def HasLength (v : Value) (w : UInt64) :=
  ∃ n, readLength #[some v] 0=.ok n ∧ n.toUInt64=w

@[inline] def Template.length? [DecidableEq V] {e : World I W V} (s : Template W V) (object : V) (len : W)
    (known : ∀ x, HasLength ((e x).object object) ((e x).scalar len)) :
    Option (Effect e (.len dst i) s m) :=
  if h : s.object? i=some object then
    some ⟨true,s.set! dst (.word (.ref len)),m,fun x=>by
      obtain ⟨n,r,word_⟩ := known x
      have len_ : readLength ((e x).slots s) i=.ok n := by
        rw [readLength,(e x).held h];exact r
      dsimp only
      simp only [runOp,len_,Env.put,word_,bind,Except.bind,pure,Except.pure];rfl⟩
  else none

end Vive.Core.Reference.Library.Adapter
