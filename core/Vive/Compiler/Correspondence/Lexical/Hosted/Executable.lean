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

def propose (call : ProviderFn σ) (symbol : Option String) (grant : Bool) (a : Memory × σ) : Option (Option Packet × Memory × σ) :=
  match symbol with
  | none => some (Task.answer grant,a)
  | some name => (call name #[] a.1 a.2).map fun (p : Effect × σ) => (Task.answer p.1.ok,p.1.mem,p.2)

theorem propose_iff (call : ProviderFn σ) :
    propose call arbiter grant (m,h) = some (v,n,k) ↔ Launch.provider (oracle call) arbiter grant (m,h) v (n,k) := by
  cases arbiter with
  | none => simp [propose,Launch.provider,Launch.direct,eq_comm]
  | some name =>
    cases hit : call name #[] m h with
    | none => simp [propose,Launch.provider,oracle,hit]
    | some pair =>
      rcases pair with ⟨out,last⟩
      simp [propose,Launch.provider,oracle,hit,eq_comm,and_comm,and_left_comm,and_assoc]

end HostFrame

namespace Borrowed

class Executable (ch : Channel) where
  send : HostFrame → Packet → ch.carrier → Option (Option Packet × ch.carrier)
  propose : Bool → ch.carrier → Option (Option Packet × ch.carrier)
  admitted : ∀ grant m v z, propose grant m = some (v,z) ↔ ch.launch grant m v z
  received : ∀ f args m v z, send f args m = some (v,z) ↔ ch.external f args m v z

instance : Executable .closed where
  send := fun _ _ _ => none
  propose := fun b x => some (Task.answer b,x)
  admitted := by simp [Channel.closed,Launch.direct,eq_comm]
  received := by simp [Channel.closed]

instance (call : HostFrame.ProviderFn σ) : Executable (.host enabled (HostFrame.oracle call) arbiter) where
  propose := HostFrame.propose call arbiter
  admitted := by
    rintro b ⟨m,h⟩ v ⟨s,k⟩
    exact HostFrame.propose_iff call
  send := fun f xs a => if enabled then f.send call xs a else none
  received := by
    rintro f xs ⟨m,state⟩ v ⟨mem,last⟩
    cases enabled <;> simp [Channel.host,f.send_iff]

end Borrowed

end Vive.Compiler.Correspondence.Lexical
