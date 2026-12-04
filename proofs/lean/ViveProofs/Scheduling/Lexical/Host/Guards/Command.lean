-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Verification
import ViveProofs.HostEntry.Budget.Host

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Core
open Vive.Compiler.Opt (ProbeABI)
open Vive.Compiler.Package (runReference WordContract)
open ViveProofs.Scheduling.Admission (Origin)
open ViveProofs.HostEntry.Budget (Exact exhausted)

private def json (abi : ProbeABI) (out : RunReport × Array ByteArray) := (abi.observe out).map Lean.toJson

variable {α : Type} [Origin α] [Layout.Interface α] {src : α}

/-- Evaluate the declared package interface with the argument and
    result codecs of the public command. Invalid nominal inputs
    produce an ordinary refusal with the original mutable bytes. -/
def interpret (src : α) (name : String) (abi : ProbeABI) (n : Nat) : Option Lean.Json :=
  if permits src name (inputs abi) then
    (Layout.interpret src name (inputs abi) n).bind fun out => (json abi out).toOption
  else some abi.refused

variable (c : Verified src p name ranges) (prep : ProbeABI.prepare p {root := name,inputs := args} = .ok abi)

include c prep in
private theorem reference (n : Nat) :
    runReference p name args ranges n =
      if permits src name (inputs abi) then runHostObserved p name (inputs abi) n >>= json abi else .ok abi.refused := by
  unfold runReference
  rw [prep]
  change (if rejected ranges abi then .ok abi.refused else abi.reference p name n) = _
  rw [rejected_eq c prep]
  cases permits src name (inputs abi)
  · rfl
  · change abi.reference p name n = _
    unfold ProbeABI.reference ProbeABI.observeReference inputs
    cases runHostObserved p name (abi.arguments.map (·.input)) n <;> rfl

include c prep in
/-- This applies at the exact fuel used by the package command. -/
theorem sound (done : runReference p name args ranges k = .ok output) :
    ∃ n, interpret src name abi n = some output := by
  rw [reference c prep] at done
  unfold interpret
  split at done
  · rename_i typed
    obtain ⟨r,read,printed⟩ := Result.bind_ok done
    obtain ⟨n,res⟩ := (Layout.nominal_iff c.body (permits_iff.mp typed)).mp ⟨k,read⟩
    exact ⟨n,by simp [typed,res,printed,Except.toOption]⟩
  · rename_i bad
    cases done
    exact ⟨0,by simp [bad]⟩

include c prep in
theorem refusal (bad : ¬ permits src name (inputs abi)) : runReference p name args ranges k = .ok abi.refused := by
  rw [reference c prep,if_neg bad]

include c prep in
/-- The range checker discharges the nominal input premise at
    the package boundary. Every finite source result has a
    unique host instruction threshold, including immediate
    rejection at budget zero for out-of-domain inputs. -/
theorem cost (result : interpret src name abi n = some output) :
    ∃ k, Exact (fun k => runReference p name args ranges k) (exhausted c.body.check.graph) output k := by
  unfold interpret at result
  split at result
  · rename_i valid
    obtain ⟨r,source,printed⟩ := Option.bind_eq_some.mp result
    have eq : json abi r = .ok output := by cases h : json abi r <;> simp_all [Except.toOption]
    obtain ⟨k,ran⟩ := (Layout.nominal_iff c.body (permits_iff.mp valid)).mpr ⟨n,source⟩
    have built : c.body.check.input = p := Except.ok.inj c.body.check.built.symm
    have made : ViveProofs.HostEntry.Prepared p name c.body.check.graph c.body.check.lexical.entry.proc := by
      simpa only [built] using c.body.check.prepared
    obtain ⟨k,h⟩ := ViveProofs.HostEntry.Budget.prepared made ran
    refine ⟨k,h.transport ?_ ?_⟩
    · intro i ok
      simp [reference c prep,valid,ok,eq,bind,Except.bind]
    · intro i err
      simp [reference c prep,valid,err,bind,Except.bind]
  · rename_i bad
    cases result
    exact ⟨0,fun k => by simp [refusal c prep bad]⟩

include c in
/-- Equality for the pure execution after the package units have
    been linked. Text input preparation is shared with the source
    interpreter. -/
theorem reference_iff :
    (∃ k, runReference p name args ranges k = .ok output) ↔
      ∃ abi n, ProbeABI.prepare p {root := name,inputs := args} = .ok abi ∧ interpret src name abi n = some output := by
  constructor
  · rintro ⟨k,done⟩
    obtain ⟨abi,ready,_⟩ := Result.bind_ok done
    obtain ⟨n,body⟩ := sound c ready done
    exact ⟨abi,n,ready,body⟩
  · rintro ⟨abi,n,ready,res⟩
    obtain ⟨k,h⟩ := cost c ready res
    exact ⟨k,h.at⟩

end ViveProofs.Scheduling.Lexical.Host.Guards
