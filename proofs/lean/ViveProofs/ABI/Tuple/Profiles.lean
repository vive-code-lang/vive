-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Profiles.Request
import ViveProofs.ABI.Tuple.Optimization

/-! Tuple publication for either C optimization profile. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros)
open Vive.Compiler.ValueABI.Rendered (Profiled Schema)
open Renderer.Optimization (Completed)
variable {sig : Schema}

theorem observed (take : Receipt style dst caller n k actual result) : ∃ b f s, actual = .returned b f s := by
  rcases result with _ | ⟨b,r⟩
  · exact take.elim
  cases b
  · exact ⟨_,_,_,take⟩
  obtain ⟨_,_,sent⟩ := take
  cases sent <;> exact ⟨_,_,_,rfl⟩

variable (c : Profiled sig graph root style action mode) (macros : Macros)

theorem invalid_destination (bad : ¬DestinationsOK c.cold.call.public_.adapter dst) :
    ∃ fuel, call c macros w dst caller fuel = declined style sig.width caller :=
  (returns c macros).mpr ⟨0,Tuple.invalid_destination _ bad 0⟩

section Graph
variable (ranges : DestinationsOK c.cold.call.public_.adapter dst) (objects : Objects c.cold.call.public_.adapter dst caller)
include ranges objects

theorem source_to_c (done : Completed graph c.cold.origin.proc policy (sig.args w) m result final) :
    final = m ∧ ∃ fuel, Receipt style dst caller sig.arity sig.width (call c macros w dst caller fuel) result := by
  obtain ⟨same,k,rec⟩ := delayed_receipt c.cold.origin c.cold.call.body (direct_within c.cold.call objects ranges) done
  obtain ⟨_,_,_,eq⟩ := observed rec
  obtain ⟨n,hit⟩ := (returns c macros).mpr ⟨k,eq⟩
  exact ⟨same,n,by rw [hit,←eq]; exact rec⟩

theorem c_to_source (done : call c macros w dst caller fuel = .returned b fields store) :
    ∃ result, Completed graph c.cold.origin.proc policy (sig.args w) m result m ∧
      Receipt style dst caller sig.arity sig.width (.returned b fields store) result := by
  obtain ⟨k,hit⟩ := (returns c macros).mp ⟨_,done⟩
  obtain ⟨_,_,_,executes⟩ := direct_within (policy := policy) (m := m) (w := w) c.cold.call objects ranges k
  exact receipt_reference c.cold.origin c.cold.call.body executes hit

end Graph

end ViveProofs.ABI.Tuple.Profiles
