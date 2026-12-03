-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Channel

/-! An executable channel chooses each reply prescribed by a functional
    provider. It yields a result exactly when the relational response
    returns that value and the corresponding memory and host state. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace HostFrame

instance typedDecision (f : HostFrame) (out : Effect) : Decidable (f.typed out) := by
  unfold typed
  infer_instance

abbrev ProviderFn (σ : Type) := String → Slots → Memory → σ → Option (Effect × σ)

def oracle (send : ProviderFn σ) : Provider.Oracle σ := fun key slots mem state reply next =>
  match key with
  | .external symbol => send symbol slots mem state = some (reply,next)
  | _ => False

def send (f : HostFrame) (call : ProviderFn σ) (ws : Packet) (world : Memory × σ) :
    Option (Option Packet × Memory × σ) := do
  if ws.length ≠ f.formals.length then none else
  let (effect,last) ← call f.symbol (initial f.formals ws) world.1 world.2
  if f.typed effect then return (some (f.packet effect),effect.mem,last)
  none

theorem send_iff (f : HostFrame) (call : ProviderFn σ) :
    f.send call ws (m,state) = some (v,mem,last) ↔ f.response (oracle call) ws (m,state) v (mem,last) := by
  by_cases size : ws.length = f.formals.length
  · cases h : call f.symbol (initial f.formals ws) m state with
    | none => simp [send,response,oracle,size,h]
    | some val =>
      obtain ⟨effect,after_⟩ := val
      by_cases valid : f.typed effect <;> simp [send,response,oracle,size,h,valid,eq_comm,and_assoc,and_left_comm,and_comm]
  · simp [send,response,size]

end HostFrame

namespace Borrowed

class Executable (ch : Channel) where
  send : HostFrame → Packet → ch.carrier → Option (Option Packet × ch.carrier)
  received : ∀ f args m v z, send f args m = some (v,z) ↔ ch.external f args m v z

instance : Executable .closed where
  send := fun _ _ _ => none
  received := by simp [Channel.closed]

instance (call : HostFrame.ProviderFn σ) : Executable (.host true (HostFrame.oracle call)) where
  send := fun f => f.send call
  received := by
    rintro f xs ⟨m,state⟩ v ⟨mem,last⟩
    exact (f.send_iff call).trans (by simp [Channel.host])

end Borrowed

end Vive.Compiler.Correspondence.Lexical
