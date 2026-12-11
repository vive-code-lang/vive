-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Custody
import Vive.C.Sync.Shared.Operands
import Vive.Core.Reference.Library.Dialogue.Layouts

/-! On each completed call the primitive initializes every stage promised by the corresponding declared ABI. For a selected port, its actual key, element type and transported descriptor identify the physical transfer. This derives Provider.Shared.accepts from the interpreted C code. -/
namespace Vive.C.Sync.Shared

open Core.Reference (Value Slots Effect Memory)
open Core.Reference.Provider.Shared (Posting accepts port? Port)
open Core.Reference.Library
open Dialogue (Matches Layout)
open SharedCell (Route)
variable {h : Heap Value} {q : Request Value} {out : Outcome Value} {effect : Effect}

theorem Transition.matched (s : Transition h q out) (given : q.effect m out.reply = some effect) :
    Matches q.op.profile q.args effect.ok effect.slots ∧ effect.mem = m := by
  cases s <;> cases given
  all_goals
    refine ⟨⟨rfl,?_⟩,rfl⟩
    first
    | exact Layout.one rfl
    | exact Layout.two rfl rfl
    | exact Layout.two rfl ⟨_,rfl⟩
    | exact Layout.three rfl rfl rfl
    | exact Layout.three rfl rfl ⟨_,rfl⟩

def message (q : Request Value) (r : Reply Value) (ty : Core.Ty) := posting ty id q r

def routeWas (route : Option Route) (args : Slots) (out : Effect) (post : Option Posting) :=
  if out.ok then match route with
    | none => post = none
    | some r => ∃ id, r.identity args out.slots = word id ∧ post = some (r.post id args out.slots)
  else post = none

theorem Transition.routed (s : Transition h q out) (given : q.effect m out.reply = some effect) :
    routeWas (q.op.route ty) q.args effect (message q out.reply ty) := by
  cases s <;> cases given <;> first | rfl | exact ⟨_,rfl,rfl⟩

theorem accepts_of (routed : routeWas ((port? d).map Route.ofPort) args effect post)
    (took : custody post before after_) : accepts d args effect before after_ := by
  unfold accepts routeWas at *
  by_cases yes : effect.ok
  rotate_left
  · rw [if_neg yes] at routed ⊢
    rw [routed] at took
    exact took
  rw [if_pos yes] at routed ⊢
  cases eq : port? d <;> rw [eq] at routed
  · change post = none at routed
    rw [routed] at took
    exact took
  · rename_i p
    obtain ⟨k,id_,rfl⟩ := routed
    change (if p.contract.fresh then effect.slots[p.handle]! else args[p.handle]!) = word k at id_
    refine ⟨k,?_,took⟩
    simp [Port.key?,Core.Reference.Provider.observe,p.resource,yes,id_,word]

theorem Transition.accepts (s : Transition h q out) (given : q.effect m out.reply = some effect)
    (port : (port? d).map Route.ofPort = q.op.route ty) :
    Core.Reference.Provider.Shared.accepts d q.args effect (bank ty id h) (bank ty id out.heap) :=
  accepts_of (port.symm ▸ s.routed given) (s.custody ty id)

theorem Transition.honored (s : Transition h q out) (given : q.effect m out.reply = some effect)
    (decl : Dialogue.abi d = q.op.profile) (port : (port? d).map Route.ofPort = q.op.route ty) :
    Core.Reference.Provider.Contract Dialogue.payload d q.args m effect ∧
      Core.Reference.Provider.Shared.accepts d q.args effect (bank ty id h) (bank ty id out.heap) := by
  obtain ⟨slots,mem⟩ := s.matched given
  rw [←decl] at slots
  exact ⟨⟨slots.published,mem.symm ▸ .empty⟩,s.accepts given port⟩

theorem Transition.wait (s : Transition h q out) (given : q.effect m out.reply = none) : out.heap = h := by
  cases s <;> cases given
  rfl

theorem resident (heap : Heap Value) (ty : Core.Ty) (shape : ∀ k c, heap k = some c → ∃ v, c.payload = SharedCell.full v) :
    SharedCell.Resident (bank ty id heap) k := by
  intro _ _ hit
  unfold bank entry at hit
  cases got : heap k <;> simp only [got] at hit
  · cases hit
  split at hit <;> cases hit
  exact shape _ _ got

end Vive.C.Sync.Shared
