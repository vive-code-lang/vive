-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Issued

/-! Refine the linked provider outcome to the complete relocated fault message. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


def FromFault (p q : Checked) (rename : Link.Renaming) (a : CheckedProc) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (args : Slots) (initial : Memory) (start : σ) (msg : String) (out : Memory) (final : σ) :=
  ∃ f ks before, Fault p a policy oracle args initial start f ks before out final ∧ relocated q rename f = some msg

theorem reported_iff (cert : Certificate p q rename root mode)
    (left : p.findProc? root = some a) (right : q.findProc? (rename root) = some b) :
    Provider.Execution q policy oracle (frame b args) [] initial start (.fault msg) out final ↔
      FromFault p q rename a policy oracle args initial start msg out final := by
  rw [fault_iff]
  have entry := begin cert left right args
  constructor
  · rintro ⟨g,ls,before,ran,rfl⟩
    obtain ⟨f,ks,origin,cur,_⟩ := backward cert.valid entry ran
    exact ⟨f,ks,before,origin,message cur (reached_worker right ran.reached)⟩
  · rintro ⟨f,ks,before,src,expected⟩
    obtain ⟨g,ls,ran,cur,_⟩ := forward cert.valid entry src
    have msg_ := message cur (reached_worker right ran.reached)
    exact ⟨g,ls,before,ran,Option.some.inj (expected.symm.trans msg_)⟩

private theorem returned (executed : Stop → Prop) :
    (∃ r, executed r ∧ Link.outcome r = some (tag,slots)) ↔ executed (.returned tag slots) := by
  constructor
  · rintro ⟨r,run,eq⟩
    cases r <;> first | contradiction | cases Option.some.inj eq; exact run
  · exact fun h => ⟨_,h,rfl⟩

/-- Exact provider semantics under the ordinary link certificate.
    Returns carry their complete slot array. Each fault message
    is obtained from the relocated PC of a real source fault. -/
theorem execution_iff (cert : Certificate p q rename root mode)
    (left : p.findProc? root = some a) (right : q.findProc? (rename root) = some b) :
    Provider.Execution q policy oracle (frame b args) [] initial start result out final ↔
      match result with
      | .returned tag slots => Provider.Execution p policy oracle (frame a args) [] initial start (.returned tag slots) out final
      | .fault msg => FromFault p q rename a policy oracle args initial start msg out final := by
  cases result with
  | fault msg => exact reported_iff cert left right
  | returned tag slots =>
    have run := cert.provider (policy := policy) (oracle := oracle) (args := args) (m := initial)
      (start := start) (final := out) (host := final) (out := some (tag,slots)) left right
    simpa only [returned] using run.symm

/-- A change of internal names may retain each authored diagnostic verbatim. -/
def Retains (p q : Checked) (rename : Link.Renaming) : Prop :=
  ∀ a ∈ p.procs, ∀ i ∈ List.range a.code.size, a.code[i]? = some .fault →
    ((q.findProc? (rename a.decl.name)).map fun b => (siteAt b i).message) = some (siteAt a i).message

instance : Decidable (Retains p q rename) := by unfold Retains; infer_instance

private theorem Retains.report (same : Retains p q rename) (root : p.findProc? n = some a)
    (fault : Fault p a policy oracle args initial start f ks m out final) :
    relocated q rename f = some (siteAt f.proc f.pc).message := by
  have found := reached_worker root fault.reached
  rw [Checked.findProc?_eq] at found
  exact same _ (List.mem_of_find?_eq_some found) _ (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fault.instruction).1)
    fault.instruction

theorem Retains.fault_iff (same : Retains p q rename) (cert : Certificate p q rename root mode)
    (left : p.findProc? root = some a) (right : q.findProc? (rename root) = some b) :
    Provider.Execution p policy oracle (frame a args) [] initial start (.fault msg) out final ↔
      Provider.Execution q policy oracle (frame b args) [] initial start (.fault msg) out final := by
  rw [reported_iff cert left right,Diagnostics.fault_iff]
  constructor
  · rintro ⟨f,ks,m,issued,rfl⟩
    exact ⟨f,ks,m,issued,same.report left issued⟩
  · rintro ⟨f,ks,m,issued,seen⟩
    exact ⟨f,ks,m,issued,Option.some.inj (seen.symm.trans (same.report left issued))⟩

end ViveProofs.Diagnostics.Linking
