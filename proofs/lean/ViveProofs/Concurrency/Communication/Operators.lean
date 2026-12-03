-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Channel

/-! Pair checks use the exact publication history and reader
    frontiers in the network analysis. FIFO transfers are compared
    independently of their word payloads. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Operators
open Exchanges (At separate)
open Waiting.Network (Reader pub)
open Authority (Store runtime event resolve)
open Vive.Standard (Local)

def normalized : Vive.Standard.Op → Vive.Standard.Op
  | .inl (.channel op) => .inl (.channel (FIFO.shape op))
  | op => op

theorem normalized.resolved (h : resolve slots op = .ok cmd) : normalized cmd = normalized (Typing.authority op) := by
  cases op <;> try {cases h; rfl}
  obtain ⟨_,_,done⟩ := Result.bind_ok h
  cases done
  rfl

private def rule (g : Vive.Publish.Raw 3) (s t : Reader) : Vive.Standard.Op → Vive.Standard.Op → Bool
  | .inl (.channel l),.inl (.channel r) => FIFO.eligible l r
  | .inl _,.inl _ => false
  | .inr (.inl l),.inr (.inl r) => Exchanges.check pub l r 1 s t g
  | .inr (.inr _),.inr (.inr _) => false
  | _,_ => true

def pair (g : Vive.Publish.Raw 3) (s t : Reader) (l r : Vive.Standard.Op) :=
  rule g s t (normalized l) (normalized r)

private theorem stream {s t : Vive.LinkProgram.Local} {g : Vive.LinkProgram.Shared} {e : Vive.LinkProgram.Event}
    (rule : FIFO.eligible x y) : At (Vive.LinkProgram.runtime 1) (.channel x) (.channel y) e s t g := by
  change At (Vive.Link.runtime Vive.System.runtime (Vive.Channel.runtime 1)) (.inr x) (.inr y) e s t g
  exact At.right (FIFO.allows rule)

private theorem left {s t : Local} {g : Store} (ok : pair g.2.1 s.2.1 t.2.1 (.inl l) (.inl r)) :
    At runtime (.inl l) (.inl r) (event cfg) s t g := by
  cases l <;> cases r <;> try contradiction
  simp only [pair,rule,normalized,FIFO.shapes] at ok
  exact At.left (stream ok)

private theorem right {s t : Local} {g : Store} (ok : pair g.2.1 s.2.1 t.2.1 (.inr l) (.inr r)) :
    At runtime (.inr l) (.inr r) (event cfg) s t g := by
  rcases l with x|x <;> rcases r with y|y
  · exact At.right (At.left (Exchanges.checked ok))
  · exact At.right separate
  · exact At.right (At.symm separate)
  · contradiction

theorem pair.commutes {s t : Local} {g : Store} (ok : pair g.2.1 s.2.1 t.2.1 l r) : At runtime l r (event cfg) s t g := by
  rcases l with l|l <;> rcases r with r|r
  · exact left ok
  · exact separate
  · exact At.symm separate
  · exact right ok

end Operators

end ViveProofs.Concurrency.Communication
