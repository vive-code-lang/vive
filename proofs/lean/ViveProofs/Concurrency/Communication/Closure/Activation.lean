-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Closure.Channel

/-! # Resolving the send and close race

    The receiver can close at either side of a refused send.
    Replaying the other actor and then closing the sender
    reaches exactly the same activations and world. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Closure
open Authority (Store runtime event)
open Vive.Channel (Queue Side)
open Vive.Runtime.Service (RunOptions)

open Agreement.Closure (sender receiver closeTx closeRx)

def Rejoin (f : Activation → World → Result (Task × World)) (a b : Activation) (w : World) :=
  ∀ {u n v z}, f a w = .ok (u,n) → f b w = .ok (v,z) →
    ∃ x y r final_, u = .active x ∧ n = w ∧ v = .active r ∧ f a z = .ok (.active y,z) ∧
      f x z = .ok final_ ∧ f y z = .ok final_

private theorem any {x : Option α} {test : α → Bool} (yes : x.any test) : ∃ a, x = some a ∧ test a := by
  cases x <;> first | contradiction | exact ⟨_,rfl,yes⟩

private theorem sending (yes : sender q pc) :
    ∃ b i y n u v, q.code[pc]? = some (.step (.protocol (.sendWord b i)) y n) ∧
      q.code[n]? = some (.step (.protocol (.channel (.close .tx))) u v) := by
  unfold sender at yes
  split at yes <;> try contradiction
  rename_i _ _ _ n op
  obtain ⟨_,exit_,ok⟩ := any yes
  unfold closeTx at ok
  split at ok <;> try contradiction
  exact ⟨_,_,_,_,_,_,op,exit_⟩

private theorem receiving (yes : receiver q pc) :
    ∃ y n, q.code[pc]? = some (.step (.protocol (.channel (.close .rx))) y n) := by
  obtain ⟨_,op,ok⟩ := any yes
  unfold closeRx at ok
  split at ok <;> try contradiction
  exact ⟨_,_,op⟩

theorem rejoin {cfg : RunOptions} {a b : Activation} (io : cfg.channelIO = false)
    (ar : a.held.1.1 = []) (br : b.held.1.1 = [])
    (l : sender a.frame.proc a.frame.pc) (r : receiver b.frame.proc b.frame.pc) :
    Rejoin (productive p cfg policy) a b w := by
  obtain ⟨_,_,_,n,u,z,request,exit_⟩ := sending l
  obtain ⟨_,_,end_⟩ := receiving r
  intro v x t y one two
  obtain ⟨word,tx,hit⟩ := (send io ar request).mp one
  obtain ⟨_,stop⟩ := (endPoint br end_).mp two
  cases hit
  cases stop
  let next := close w .rx
  have invoke (before : World) : productive p cfg policy (refused a n before) next =
      .ok (.active (ending a u .tx),close next .tx) := by
    have pc : (refused a n before).frame.proc.code[(refused a n before).frame.pc]? =
        some (.step (.protocol (.channel (.close .tx))) u z) := exit_
    exact (endPoint rfl pc).mpr ⟨tx,rfl⟩
  exact ⟨_,_,_,_,rfl,rfl,rfl,(send io ar request).mpr ⟨word,tx,rfl⟩,invoke w,invoke next⟩

end Closure

end ViveProofs.Concurrency.Communication
