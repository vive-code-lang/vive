-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Entry
import Vive.Core.Check.Declared
import Vive.Core.Check.Flow.RecordLookup

/-! Nominal lookup is preserved through declaration ordering, and
    physical layout through elaboration, SSA and literal interning. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

def Emitted (p : Checked) := ∀ q ∈ p.procs, body q →
  ∃ c t, Issued q c t ∧ Check.SameLookup c.scope.program.records p.records

theorem emits {origin : Admission.Origin} (o : origin.Produces p concrete excluded q) : Emitted q := by
  intro r member impl
  obtain ⟨d,_,b,t,_,sent⟩ := emitted o member impl
  have lookup : Check.SameLookup origin.source.records q.records := by
    rw [o.image,Methods.inherit_records,ByteLiterals.intern_records]
    exact Check.declaration_lookup o.declarations
  exact ⟨_,t,sent,lookup⟩

theorem check_emitted (done : check p = .ok checked) : Emitted checked := by
  obtain ⟨_,o⟩ := check_bodies done
  exact emits o

theorem recheck_emitted {image : KeyLower.ConcreteImage} (done : image.recheck = .ok checked) : Emitted checked := by
  obtain ⟨_,o⟩ := image.recheck_bodies done
  exact emits o

@[simp] theorem home_place (s : Slot) : (Admission.home s).placeHome = s.placeHome := by
  unfold Admission.home Admission.unpool
  split <;> rfl

theorem Issued.products (made : Issued q c t) (records : Check.SameLookup c.scope.program.records p.records) :
    Check.Flow.Products c.scope (env p q.decl plan) := by
  constructor
  · intro a ids
    have home (i) : (c.scope.slot i).placeHome = ((env p q.decl plan).slot i).placeHome := by
      simpa using congrArg Slot.placeHome (made.home (p := p) (plan := plan) i).symm
    simp only [Check.partition,home]
  · exact fun i => (made.ty i).symm
  exact congrFun records

end ViveProofs.Typing.Producer
