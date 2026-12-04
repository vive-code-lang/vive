-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement
import Vive.Core.Check.Sharing.Admission

/-! The compiler runs all three permission and sharing checks on the
    same graph. Its input inventory includes every original declaration
    before the additional concrete safety instances. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open AdmissionInstances Result

def Includes (p s : Checked) :=
  ∀ q ∈ p.procs, ∃ r ∈ s.procs, r.decl = q.decl ∧ (Parallel.hasGate q → Parallel.hasGate r)

private theorem binds_gate (found : Parallel.hasGate q) : Parallel.hasGate (bindCalls d [] q) := by
  unfold Parallel.hasGate at found ⊢
  obtain ⟨i,hi,gate⟩ := Array.any_eq_true.mp found
  split at gate <;> try contradiction
  rename_i y z hit
  let f := fun ins => calls d.methods d.names [] ins (!q.decl.params.isEmpty)
  obtain ⟨m,_,r⟩ := SSA.build_typed_reads q.decl (q.code.map f) d.signatures (fun _ => []) i
  rw [Array.getElem?_map,getElem?_pos q.code i hi,hit] at r
  change (bindCalls d [] q).code[i]? = some (.step .joinStart y z) at r
  obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp r
  exact Array.any_eq_true.mpr ⟨i,h,by rw [eq]⟩

private theorem prepared {p s : Checked} (loaded : AdmissionInstances.prepare p xs src = .ok (s,visits,ys))
    (len : p.procs.length = src.length) : Includes p s ∧ s.procs.length = ys.length := by
  unfold AdmissionInstances.prepare at loaded
  dsimp only at loaded
  split at loaded
  · cases loaded
    exact ⟨fun q m => ⟨q,m,rfl,id⟩,len⟩
  simp only [pure_bind] at loaded
  obtain ⟨more,_,out⟩ := bind_ok loaded
  cases h : more.unzip
  rw [h] at out
  cases out
  refine ⟨fun q m => ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),rfl,binds_gate⟩,?_⟩
  have cnt : more.unzip.1.length = more.unzip.2.length := by simp [List.unzip_eq_map]
  simp only [h] at cnt
  simp only [List.length_append,List.length_map,len,cnt]

private theorem scanned (accepted : Admission.checkBindings raw mode finish {} none ex = .ok value_)
    (selected : Admission.prepareBindings raw mode {} none ex = .ok unit)
    (stage : Admission.Safety unit s visits) : ScalarInputs.Scanned s ∧ Includes unit.checked s := by
  obtain ⟨xs,read_,path⟩ := stage
  by_cases active : Admission.specializes unit.checked
  · simp only [active,if_true] at path
    obtain ⟨ys,produced⟩ := path
    obtain ⟨contains,aligned⟩ := prepared produced (by simpa using congrArg List.length (Admission.prepared_names selected))
    unfold Admission.checkBindings at accepted
    obtain ⟨_,made,accepted⟩ := bind_ok accepted
    cases Except.ok.inj (made.symm.trans selected)
    obtain ⟨_,_,accepted⟩ := bind_ok accepted
    unfold Admission.specializes at active
    simp only [active,if_true,pure_bind] at accepted
    obtain ⟨_,orig,accepted⟩ := bind_ok accepted
    cases Except.ok.inj (orig.symm.trans read_)
    obtain ⟨_,_,scan⟩ := bind_ok accepted
    obtain ⟨_,again,scan⟩ := bind_ok scan
    cases Except.ok.inj (again.symm.trans produced)
    obtain ⟨_,calls_,scan⟩ := bind_ok scan
    obtain ⟨_,use,_⟩ := bind_ok scan
    exact ⟨⟨ys,aligned,calls_,use⟩,contains⟩
  simp only [active,if_false] at path
  rw [path.1]
  exact ⟨Admission.scanned selected accepted (Bool.eq_false_iff.mpr active),fun q m => ⟨q,m,rfl,id⟩⟩

theorem disabled (records : s.records = p.records) (has : Includes p s)
    (off : Requirements.needsInference s = false) : Requirements.needsInference p = false := by
  simp [Requirements.needsInference,Requirements.hasWorkers,Requirements.hasDestinations,records] at off ⊢
  obtain ⟨⟨⟨decl,params⟩,workers⟩,dest,slots⟩ := off
  refine ⟨⟨⟨decl,?_⟩,?_⟩,dest,?_⟩
  · intro q mem
    obtain ⟨r,m,same,_⟩ := has q mem
    rw [←same]
    exact params r m
  · intro q mem
    obtain ⟨r,m,same,gate⟩ := has q mem
    obtain ⟨⟨⟨ng,mode⟩,safe⟩,effects⟩ := workers r m
    rw [same] at mode safe effects
    refine ⟨⟨⟨?_,mode⟩,safe⟩,effects⟩
    cases h : Parallel.hasGate q
    · rfl
    rw [gate h] at ng
    contradiction
  intro q mem
  obtain ⟨r,m,same,_⟩ := has q mem
  rw [←same]
  exact slots r m

def AllChecks (unit : Admission.Prepared) :=
  ∃ s visits, Admission.Safety unit s visits ∧ Admission.Authorized s visits [] ∧ ScalarInputs.Scanned s ∧ Includes unit.checked s

private theorem allChecks (accepted : Admission.checkBindings raw mode finish {} none ex = .ok value_)
    (selected : Admission.prepareBindings raw mode {} none ex = .ok unit) : AllChecks unit := by
  obtain ⟨s,visits,stage,infer_⟩ := Admission.authorized accepted selected
  exact ⟨s,visits,stage,infer_,scanned accepted selected stage⟩

theorem admission (ok : Vive.Core.check raw = .ok p) : ∃ unit, unit.checked = p ∧ AllChecks unit := by
  obtain ⟨unit,run,eq⟩ := check_prepared ok
  unfold Vive.Core.check withChecked withCheckedBindings at ok
  exact ⟨unit,eq,allChecks ok run⟩

end ViveProofs.Typing.Producer.SafetyAgreement
