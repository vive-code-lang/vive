-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Dependencies
import Vive.Core.Typing.Contracts
import Vive.Core.CallFrame.Checks

/-! The scalar forwarding worklist schedules aliases of an ordinary
    generic and the argument positions reached by physical calls. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Forwarding Formal)

theorem indexed (g : Checked) : Forwarding.indexed g = Forwarding.direct g :=
  Typing.Contracts.forwarding_indexed g

abbrev children (g : Checked) := ScalarInputs.children (.direct g) (ScalarInputs.visit (.direct g))

def Alias (g : Checked) (from_ to_ : Formal) :=
  ∃ ts, (ts,to_.1) ∈ ScalarInputs.specializations g from_.1 ∧ from_.2 = to_.2

private theorem outgoing (q : CheckedProc) : j ∈ CallFrame.forwards q.code (· == i) ↔ Sends q i j := by
  obtain ⟨name,j⟩ := j
  rw [CallFrame.forwards_iff]
  simp [Sends,List.mk_mem_zipIdx_iff_getElem?]

theorem forwards (g : Checked) :
    j ∈ children g k ↔ Alias g k j ∨ ∃ q, g.findProc? k.1 = some q ∧ Sends q k.2 j := by
  obtain ⟨name,i⟩ := j
  unfold children ScalarInputs.children ScalarInputs.visit
  rw [List.mem_append]
  apply or_congr
  · change (name,i) ∈ (ScalarInputs.specializations g k.1).map (fun row => (row.2,k.2)) ↔ _
    simp [Alias,Prod.exists,←and_assoc]
  · change (name,i) ∈ (g.findProc? k.1).elim [] (fun q => CallFrame.forwards q.code (· == k.2)) ↔ _
    cases g.findProc? k.1
    · simp
    · rw [Option.elim_some,outgoing]
      simp

theorem child {g : Checked} (ordinary : g.methods = []) (lookup : g.findProc? k.1 = some q) :
    j ∈ children g k ↔ Sends q k.2 j := by
  rw [forwards,lookup]
  simp [Alias,ScalarInputs.specializations,ordinary,List.lookup,lookup]

end ViveProofs.Inputs.Scalar
