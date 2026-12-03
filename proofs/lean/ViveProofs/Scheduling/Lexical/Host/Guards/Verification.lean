-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Comparison
import ViveProofs.Scheduling.Lexical.Host.Guards.Arguments
import ViveProofs.Scheduling.Lexical.Host.Guards.Contracts
import ViveProofs.Scheduling.Lexical.Host.Layout.Retained

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Core
open Vive.Compiler.Opt (ProbeABI)
open Vive.Compiler.Package (WordContract)
open Vive.Compiler.Correspondence.Lexical
open ViveProofs.Scheduling.Admission (Declarations)

def validates (ranges : List WordContract) (positions : List Bool) (expected : Shape) :=
  Formula.agree (entry ranges positions) (shape expected positions)

/-- Equivalence for every carrier packet with this arrangement of
    word and view arguments. The guard on each variant payload
    participates only when its tag is active. -/
theorem validates_iff (cert : validates ranges slots expected) (order : mask xs = slots) :
    ranges.all (·.accepts xs.toArray) ↔ expected.contains (xs.filterMap id) := by
  rw [←entry_iff,←shape_iff,order]
  exact Formula.agree_iff cert _

structure Verified (src : Declarations) (input : Checked) (name : String) (ranges : List WordContract) where
  body : Layout.Verified src input name true
  proc : CheckedProc
  selected : input.entry name = .ok proc
  guards : validates ranges (types proc) body.check.lexical.entry.defn.decl.inputs

def certify (src : Declarations) (input : Checked) (name : String) (ranges : List WordContract) :
    Result (Verified src input name ranges) :=
  match hit : input.entry name with
  | .error why => .error why
  | .ok q => do
    let body ← Layout.certify src input name true
    if ok : validates ranges (types q) body.check.lexical.entry.defn.decl.inputs then return ⟨body,q,hit,ok⟩
    throw "package entry ranges differ from the source parameter domains"

def permits (src : Declarations) (name : String) (xs : List HostInput) :=
  ((Borrowed.Program.catalog src).find name).any (fun d => decide (d.decl.inputs.contains (Host.words xs)))

theorem permits_iff : permits src k xs ↔ Host.accepted (.ok (Borrowed.Program.catalog src)) k xs := by
  unfold permits Host.accepted
  cases h : (Borrowed.Program.catalog src).find k <;> simp [h]

variable (c : Verified src p name ranges)

include c in
private theorem original : (Borrowed.Program.catalog src).find name = some c.body.check.lexical.entry.defn := by
  have same : c.body.check.original = src := Except.ok.inj c.body.check.resolved.symm
  have read : (Borrowed.Program.catalog c.body.check.original).find name = some c.body.check.lexical.entry.defn :=
    c.body.check.lexical.entry.body
  simpa only [same] using read

def rejected (ranges : List WordContract) (abi : ProbeABI) :=
  ranges.any (!·.accepts (abi.arguments.toArray.map (·.word?)))

include c in
theorem rejected_eq (prep : ProbeABI.prepare p {root := name,inputs := values_} = .ok abi) :
    rejected ranges abi = !permits src name (inputs abi) := by
  have eq := validates_iff c.guards (prepared c.selected prep)
  rw [scalars] at eq
  have ok : ranges.all (·.accepts (values abi).toArray) ↔ permits src name (inputs abi) := by
    simpa [permits,original c] using eq
  unfold rejected
  have cells : abi.arguments.toArray.map (·.word?) = (values abi).toArray := by simp [values]
  rw [cells]
  cases h : permits src name (inputs abi)
  · simp [h] at ok
    simpa using ok
  · simpa using ok.mpr h

end ViveProofs.Scheduling.Lexical.Host.Guards
