-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Replay

/-! A receipt identifies the native operation, prepared arguments,
    memory at the call, complete returned effect, and host states
    before and after the reply. Replay restricts the original oracle
    to these precise receipts. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

structure Call where
  leaf : NativeLeaf
  slots : Slots
  before : Memory
  reply : Effect

structure Receipt (σ : Type) where
  call : Call
  prior : σ
  next : σ

abbrev Journal (σ : Type) := Tape (Receipt σ)

def stamp (e : Option Call) (a b : σ) : Option (Receipt σ) := e.map fun call => ⟨call,a,b⟩

def provided (o : Provider.Oracle σ) (a : σ) (e : Option Call) (b : σ) :=
  match e with
  | none => b = a
  | some call => o call.leaf call.slots call.before a call.reply b

def writer : Provider.Oracle (Option Call) := fun k xs m _ out v => v = some ⟨k,xs,m,out⟩

@[simp] theorem written : provided writer none entry event ↔ event = entry := by
  cases entry <;> rfl

def replay (oracle : Provider.Oracle σ) (tape : Journal σ) : Provider.Oracle (σ × Nat) :=
  fun key args m a effect b => oracle key args m a.1 effect b.1 ∧
    tape a.2 = some ⟨⟨key,args,m,effect⟩,a.1,b.1⟩ ∧ b.2 = a.2+1

theorem provided_replay : provided (replay oracle tape) (s,i) mark (t,j) ↔
    provided oracle s mark t ∧ Allowed tape i (stamp mark s t) ∧ j = bump i (stamp mark s t) := by
  cases mark <;> simp [provided,replay,stamp,Allowed,bump]

def replies (tape : Journal σ) : Progress.Responses σ := fun i => (tape i).map (fun r => (r.call.reply,r.next))

theorem as_response (h : replay oracle tape k args mem before ret next) :
    Progress.resolve oracle (replies tape) k args mem before ret next := by
  exact ⟨h.1,by simp [replies,h.2.1],h.2.2⟩

theorem functional : Provider.Functional (replay oracle tape) :=
  fun x y => Progress.resolve.functional (as_response x) (as_response y)

theorem valid {enabled : Bool} (ok : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle)) :
    Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g (replay oracle tape)) := by
  have offered : enabled → Lexical.HostFrame.conforms g (replay oracle tape) := by
    intro en n f hit args m state val out width call
    exact (Lexical.Launch.supplies.rest ok) en hit width call.1
  cases arbiter
  · exact offered
  · exact ⟨ok.1,offered⟩

end ViveProofs.Expressions.History
