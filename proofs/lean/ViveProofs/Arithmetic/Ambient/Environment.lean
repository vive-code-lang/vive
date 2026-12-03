-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Flush

/-!
# An ambient IEEE provider with accumulated status

The state carries the current rounding mode, controls for subnormal
inputs and outputs, enabled exceptions and sticky flags. If a newly
raised condition is enabled, the step has no ordinary return. A
returning operation preserves controls
and unions its newly raised flags with the caller's status. A refused
input performs no event and preserves all state.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE.Ambient

structure State where
  mode : Mode
  subnormals : Subnormals := {}
  enabled : Flags := {}
  sticky : Flags := {}
  deriving DecidableEq, Repr

def allowed (policy : Profile) (st : State) (e : Event) := (conditions policy st.subnormals st.mode e).Disjoint st.enabled

def advance (policy : Profile) (st : State) (e : Event) :=
  {st with sticky := st.sticky.merge (conditions policy st.subnormals st.mode e)}

def service (policy : Profile) : Environment State := fun e st v next =>
  allowed policy st e ∧ Delivered st.subnormals st.mode e v ∧ next = advance policy st e

theorem ordinary (policy : Profile) (st : State) (e : Event) :
    (∃ v next, Execute (service policy) st (.invoke e) (some v) next) ↔ allowed policy st e := by
  constructor
  · rintro ⟨_,_,h⟩
    cases h with | invoke call _ => exact call.1
  · intro h
    have valid := delivered_valid st.subnormals st.mode e
    exact ⟨_,_,.invoke ⟨h,valid,rfl⟩ valid.returns⟩

theorem accumulated (policy : Profile) (st : State) (e : Event) (f : Flag) :
    (advance policy st e).sticky.raised f ↔ st.sticky.raised f ∨ (conditions policy st.subnormals st.mode e).raised f :=
  Flags.merge_iff ..

theorem behavior (h : Execute (service policy) before action result after) :
    after.mode = before.mode ∧ after.subnormals = before.subnormals ∧ after.enabled = before.enabled ∧ ∀ f, before.sticky.raised f → after.sticky.raised f := by
  cases h with
  | refuse => exact ⟨rfl,rfl,rfl,fun _ old => old⟩
  | invoke call _ =>
    obtain ⟨_,_,rfl⟩ := call
    exact ⟨rfl,rfl,rfl,fun _ old => (accumulated ..).mpr (Or.inl old)⟩

theorem exec_iff (valid : Supplied op.inputs xs) :
    Instruction.Exec op (service policy) xs before out after ↔
      (op.prepare xs = some .refuse ∧ out = none ∧ after = before) ∨
      ∃ e v, op.prepare xs = some (.invoke e) ∧ allowed policy before e ∧ Delivered before.subnormals before.mode e v ∧
        out = some v ∧ after = advance policy before e := by
  constructor
  · rintro ⟨_,_,prep,step⟩
    cases step with
    | refuse => exact .inl ⟨prep,rfl,rfl⟩
    | invoke h _ => exact .inr ⟨_,_,prep,h.1,h.2.1,rfl,h.2.2⟩
  · rintro (⟨prep,rfl,rfl⟩|⟨e,v,prep,ok,answer,rfl,rfl⟩)
    · exact ⟨valid,_,prep,.refuse⟩
    · exact ⟨valid,_,prep,.invoke ⟨ok,answer,rfl⟩ answer.returns⟩

theorem prepare_total (valid : Supplied (Instruction.inputs op) xs) : ∃ a, op.prepare xs = some a := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w,ws⟩⟩⟩⟩ <;> cases op <;>
    first | exact ⟨_,rfl⟩ | simp [Supplied,Instruction.inputs] at valid

theorem progress (valid : Supplied (Instruction.inputs op) xs) (masked : st.enabled = {}) :
    ∃ out after, op.Exec (service policy) xs st out after := by
  obtain ⟨a,prep⟩ := prepare_total valid
  cases a with
  | refuse => exact ⟨_,_,valid,_,prep,.refuse⟩
  | invoke e =>
    have ok : allowed policy st e := by rw [allowed,masked]; exact Flags.disjoint_empty _
    obtain ⟨v,after,step⟩ := (ordinary policy st e).mpr ok
    exact ⟨_,after,valid,_,prep,step⟩

end ViveProofs.Arithmetic.Ambient
