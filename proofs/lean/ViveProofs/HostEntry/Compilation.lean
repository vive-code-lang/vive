-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry
import ViveProofs.Execution.Assembly.Source

/-! Public host execution from ordinary source admission. The source
    fragment is interpreted under the same preservation plan as the
    forced specialization, before the reference assembly policy. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference
open Execution (Produced)

/-- The declaration and storage premises of the compiler's typing
    derivation, with the actual specialization's preservation plan. -/
def Fragment (p : Checked) (entry : String) :=
  ∃ g, lowerKeys p entry = .ok g ∧ ViveProofs.Typing.Producer.Fragment g.declineAssembly (CallFrame.infer g)

theorem Prepared.produced (prep : Prepared p name g proc) (lib : Execution.Specialization.Library)
    (source : Execution.Specialization.Source p) (forms : RecordForms p.records)
    (fragment : Fragment p name) (ordinary : Typed.Unscheduled g) : ∃ n, Produced g name n := by
  obtain ⟨base,lower,ok⟩ := fragment
  obtain ⟨old,checked,eq⟩ := prep.specialized
  cases Except.ok.inj (lower.symm.trans checked)
  subst g
  exact Execution.Assembly.issued lib source forms lower ok ordinary prep.resolved
    (Typed.Internal.of_closed prep.closed _ (findDecl?_member prep.resolved).1)

theorem Prepared.compiled (prep : Prepared p name g proc) (lib : Execution.Specialization.Library)
    (src : Vive.Compiler.fromFiles files = .ok p) (fragment : Fragment p name)
    (tags : Typed.WordTags g.records) (ordinary : Typed.Unscheduled g) : ∃ n, Serial g name n := by
  have forms := Vive.Compiler.file_forms src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,checked⟩ := Result.bind_ok src
  obtain ⟨n,h⟩ := prep.produced lib (.of_check checked) forms fragment ordinary
  exact ⟨n,.image h.image h.typed tags ordinary⟩

/-- On data of the declared input types, every fuel and allocation
    policy gives a complete report or the exact fuel diagnostic. The
    host entry includes assembly refusal, caller restoration and unwind. -/
theorem run_compiled (lib : Execution.Specialization.Library) (src : Vive.Compiler.fromFiles files = .ok p)
    (make : prepareHostEntry p name = .ok e) (fragment : Fragment p name)
    (tags : Typed.WordTags e.program.records) (ordinary : Typed.Unscheduled e.program)
    (values : ValidInputs e.program.records e.proc.decl.args xs) :
    Response e.program e.proc xs policy fuel (runHostObserved p name xs fuel policy) := by
  have prep := Prepared.checked make
  obtain ⟨n,s⟩ := prep.compiled lib src fragment tags ordinary
  exact run_files src prep s values

/-- In ordinary frame storage, the release stream of every completed
    invocation contains each issued owner exactly once. -/
theorem compiled_accounts (lib : Execution.Specialization.Library) (src : Vive.Compiler.fromFiles files = .ok p)
    (make : prepareHostEntry p name = .ok e) (fragment : Fragment p name)
    (tags : Typed.WordTags e.program.records) (ordinary : Typed.Unscheduled e.program)
    (storage : ∀ n, Typing.WellTyped e.program name n → Typed.Accounting.NoPools e.program name n)
    (observed : runHostObserved p name xs fuel policy = .ok (report,regions)) : Accounted report := by
  have prep := Prepared.checked make
  obtain ⟨n,s⟩ := prep.compiled lib src fragment tags ordinary
  exact prep.accounts (s.accounting (prep.forms (Vive.Compiler.file_forms src)) (storage n s.typed)) ordinary observed

end ViveProofs.HostEntry
