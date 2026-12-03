-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Profiles.Request
import ViveProofs.ABI.Tuple.Lexical

/-! Tuple publication for either C optimization profile. Finite
    calls agree with the original graph and with a validated
    lexical packet program. A nonterminating packet program
    gives a continuing C state at every finite budget. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros)
open Vive.Compiler.Correspondence
open Vive.Compiler.ValueABI (words Signature)
open Vive.Compiler.ValueABI.Rendered (Profiled Schema)
open Renderer.Optimization (Completed)
variable {sig : Schema} {xs : List UInt64}

private theorem observed (take : Receipt style dst caller n k actual result) : ∃ b f s, actual = .returned b f s := by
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

theorem malformed {sig : Signature env fn} (c : Profiled sig graph root style action mode)
    (macros : Macros) (bad : ¬sig.legal w) : ∃ fuel, call c macros w dst caller fuel = declined style sig.output.width caller := by
  obtain ⟨k,h⟩ := Tuple.malformed c.cold.call bad
  exact (returns c macros).mpr ⟨0+k,h dst caller 0⟩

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

theorem canonical {sig : Signature env fn} (c : Profiled sig graph root style action mode) (macros : Macros)
    (result : Vive.Compiler.ValueABI.Results.Returns graph sig c.cold.origin.proc)
    (objects : Objects c.cold.call.public_.adapter dst caller) (ranges : DestinationsOK c.cold.call.public_.adapter dst)
    (done : call c macros w dst caller fuel = .returned true fields store) :
    Canonical sig.output style dst caller (.returned true fields store) := by
  obtain ⟨_,run_,rec⟩ := c_to_source (policy := {}) (m := {}) c macros ranges objects done
  exact canonical_receipt (result _) c.cold.origin.physical.1 run_ rec

theorem argument_list (len : xs.length = sig.arity) :
    call c macros (words xs) = run macros action (xs.map transport) := by
  unfold call
  rw [←len,argument_values]

variable (l : Lexical.Validation p graph names valueRoot root form) (len : xs.length = sig.arity)
  (ranges : DestinationsOK c.cold.call.public_.adapter dst) (objects : Objects c.cold.call.public_.adapter dst caller)
include l len ranges objects

theorem lexical_iff : p.produces valueRoot xs value ↔
    ∃ fuel, Reply style sig.width dst caller (run macros action (xs.map transport) dst caller fuel) value := by
  rw [←argument_list c macros len,Tuple.lexical_iff c.cold l len ranges objects]
  constructor
  · rintro ⟨k,sent⟩
    obtain ⟨_,_,eq⟩ := sent.status
    obtain ⟨n,hit⟩ := (returns c macros).mpr ⟨k,eq⟩
    exact ⟨n,by rw [hit,←eq]; exact sent⟩
  · rintro ⟨n,sent⟩
    obtain ⟨_,_,eq⟩ := sent.status
    obtain ⟨k,hit⟩ := (returns c macros).mp ⟨n,eq⟩
    exact ⟨k,by rw [hit,←eq]; exact sent⟩

theorem continues_iff : (∀ value, ¬p.produces valueRoot xs value) ↔
    ∀ fuel, ∃ st, run macros action (xs.map transport) dst caller fuel = .running st := by
  rw [←argument_list c macros len]
  constructor
  · intro absent n
    cases eq : call c macros (words xs) dst caller n with
    | running st => exact ⟨st,rfl⟩
    | undefined => exact (defined c macros ranges objects eq).elim
    | returned =>
      obtain ⟨k,hit⟩ := (returns c macros).mp ⟨_,eq⟩
      obtain ⟨_,cont⟩ := (Tuple.continues_iff c.cold l len ranges objects).mp absent k
      rw [hit] at cont
      cases cont
  · intro all value done
    obtain ⟨k,rec⟩ := (Tuple.lexical_iff c.cold l len ranges objects).mp done
    obtain ⟨_,_,hit⟩ := rec.status
    obtain ⟨n,eq⟩ := (returns c macros).mpr ⟨k,hit⟩
    obtain ⟨_,live⟩ := all n
    rw [eq] at live
    cases live

end ViveProofs.ABI.Tuple.Profiles
