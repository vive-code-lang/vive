-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Products

/-! On a single-place FIFO, a blocking send and receive cannot both
    transfer a message in the same state. Closing the sender
    commutes with an enabled receive, which removes the pending
    message even after the close. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace FIFO
open Vive.Channel
open Exchanges (At)

private theorem sendReceive : At (Vive.Channel.runtime 1) (.send true msg) (.recv true ty) io i j g := by
  intro x y u z h k s t
  have tx : i.owned.tx && g.ends.tx := by
    by_cases owns : i.owned.tx && g.ends.tx
    · exact owns
    · simp [Vive.Channel.runtime,raw,owns] at s
  have rx : j.owned.rx && g.ends.rx := by
    by_cases owns : j.owned.rx && g.ends.rx
    · exact owns
    · simp [Vive.Channel.runtime,raw,owns] at t
  obtain ⟨mine,open_⟩ := Bool.and_eq_true_iff.mp tx
  obtain ⟨yours,peer⟩ := Bool.and_eq_true_iff.mp rx
  cases io
  · simp [Vive.Channel.runtime,raw,mine,open_,yours,peer] at s t
    obtain ⟨rfl,rfl,rfl⟩ := s
    obtain ⟨rfl,rfl,rfl⟩ := t
    exact ⟨g,by simp [Vive.Channel.runtime,raw,yours,peer],by simp [Vive.Channel.runtime,raw,mine,open_,peer]⟩
  · cases queue : g.pending
    · simp [Vive.Channel.runtime,raw,yours,peer,open_,queue] at t
      contradiction
    · simp [Vive.Channel.runtime,raw,mine,open_,peer,queue] at s
      contradiction

private theorem closeReceive : At (Vive.Channel.runtime 1) (.close .tx) (.recv true ty) io i j g := by
  intro x y u z h k s t
  simp [Vive.Channel.runtime,raw,Rights.has] at s
  obtain ⟨⟨mine,open_⟩,rfl,rfl,rfl⟩ := s
  have rx : j.owned.rx && g.ends.rx := by
    by_cases owns : j.owned.rx && g.ends.rx
    · exact owns
    · simp [Vive.Channel.runtime,raw,owns] at t
  obtain ⟨yours,peer⟩ := Bool.and_eq_true_iff.mp rx
  refine ⟨k.close .tx,?_⟩
  cases io
  · simp [Vive.Channel.runtime,raw,yours,peer] at t
    obtain ⟨rfl,rfl,rfl⟩ := t
    simp [Vive.Channel.runtime,raw,mine,open_,yours,peer,Queue.close,Rights.drop,Rights.has]
  · cases queue : g.pending
    · simp [Vive.Channel.runtime,raw,yours,peer,open_,queue] at t
      contradiction
    · simp [Vive.Channel.runtime,raw,yours,peer,queue] at t
      obtain ⟨kind,rfl,rfl,rfl⟩ := t
      simp [Vive.Channel.runtime,raw,mine,open_,yours,peer,queue,kind,Queue.close,Queue.pop,Rights.drop,Rights.has]

private theorem closing : At (Vive.Channel.runtime 1) (.close .tx) (.close .rx) io i j g := by
  intro x y u z h k s t
  simp [Vive.Channel.runtime,raw,Rights.has] at s t
  obtain ⟨⟨mine,open_⟩,rfl,rfl,rfl⟩ := s
  obtain ⟨⟨yours,peer⟩,rfl,rfl,rfl⟩ := t
  refine ⟨(g.close .rx).close .tx,?_⟩
  simp [Vive.Channel.runtime,raw,Rights.has,Rights.drop,Queue.close,mine,open_,yours,peer]

def localTest : Vive.Channel.Op → Bool
  | .matches _ | .wasClosed => true
  | _ => false

private theorem reads (local_ : localTest o) : At (Vive.Channel.runtime 1) o v io i j g := by
  intro x y u z h k s t
  cases o <;> try contradiction
  all_goals cases s; exact ⟨k,t,rfl⟩

def directed : Vive.Channel.Op → Vive.Channel.Op → Bool
  | .send true _,.recv true _ | .close .tx,.recv true _ | .close .tx,.close .rx => true
  | o,_ => localTest o

private theorem first (ok : directed o v) : At (Vive.Channel.runtime 1) o v io i j g := by
  unfold directed at ok
  split at ok
  · exact sendReceive
  · exact closeReceive
  · exact closing
  · exact reads ok

def eligible (o v : Vive.Channel.Op) := directed o v || directed v o

theorem allows (ok : eligible o v) : At (Vive.Channel.runtime 1) o v io i j g := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact first h
  · exact At.symm (first h)

def shape : Vive.Channel.Op → Vive.Channel.Op
  | .send block _ => .send block (.word 0)
  | o => o

private theorem directed_shape : directed (shape o) (shape v) = directed o v := by
  cases o <;> cases v <;> try rfl
  all_goals repeat' first | rfl | cases ‹Bool› | cases ‹Vive.Channel.Side›

theorem shapes : eligible (shape o) (shape v) = eligible o v := by
  simp only [eligible,directed_shape]

end FIFO

end ViveProofs.Concurrency.Communication
