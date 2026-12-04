-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Layout
import Vive.Core.Disposal.Issued
import Vive.Core.KeyLower.Defaults

/-! A concrete method-free call site survives the safety graph’s type instantiation. Its dispatch therefore inherits the validated gate of the safety graph. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open AdmissionInstances (nameInstances bindCalls dispatchFor)
open KeyLower

def Plain (p : Checked) (name : String) := p.methods.lookup name = none ∨ p.methods.lookup name = some {hasDefault := false}

theorem unbound (no : p.methods.Unbound) (n : String) : Plain p n := by
  cases h : p.methods.lookup n with
  | none => exact Or.inl h
  | some decl =>
    right
    obtain ⟨before,after,list,_⟩ := List.lookup_eq_some_iff.mp h
    have value : decl = {hasDefault := false} := no (n,decl) (by rw [list]; simp)
    rw [h,value]

def Stable (p : Checked) (q : CheckedProc) :=
  ∀ {pc : Nat} {n ts args ws y z}, q.code[pc]? = some (.step (.call n ts args ws) y z) → ts = [] ∧ Plain p n

private theorem absent (n : String) (xs : List ProcInstance) :
    (nameInstances p xs).lookup ⟨n,[]⟩ = none := by
  cases h : (nameInstances p xs).lookup ⟨n,[]⟩ with
  | none => rfl
  | some key =>
    obtain ⟨before,after,at_,_⟩ := List.lookup_eq_some_iff.mp h
    have bad := Disposal.nameInstances_keys p xs
    have has : (⟨n,[]⟩ : ProcInstance) ∈ (nameInstances p xs).map Prod.fst := by rw [at_]; simp
    rw [bad] at has
    have := (List.mem_filter.mp has).2
    contradiction

private theorem call (plain : Plain p n) : AdmissionInstances.calls p.methods (nameInstances p xs) []
    (.step (.call n [] args ws) y z) symbolic = .step (.call n [] args ws) y z := by
  have missing := absent (p:=p) n xs
  rcases plain with none_ | empty_ <;>
    simp [AdmissionInstances.calls,AdmissionInstances.actualTypes,MethodTable.target?, *,ProcedureBindings.fixedReceiver?,
      ProcedureBindings.receiverTarget?,ProcedureBindings.familyTarget?]

theorem Stable.bind (ok : Stable p q) (all : List ProcInstance) :
    Layout q (bindCalls (dispatchFor p (nameInstances p all)) [] q) := by
  let f := fun ins=>AdmissionInstances.calls p.methods (nameInstances p all) [] ins (!q.decl.params.isEmpty)
  have invariant {pc : Nat} {ins} (hit : q.code[pc]? = some ins) : f ins = ins := by
    cases ins <;> try rfl
    rename_i op y z
    cases op <;> try rfl
    case call =>
      obtain ⟨rfl,plain⟩ := ok hit
      exact call plain
  have unchanged : q.code.map f = q.code := by
    apply Array.ext
    · simp
    intro i _ hi
    rw [Array.getElem_map]
    exact invariant (getElem?_pos q.code i hi)
  have match_ : (dispatchFor p (nameInstances p all)).methods = p.methods ∧
      (dispatchFor p (nameInstances p all)).names = nameInstances p all := by
    unfold dispatchFor
    exact ⟨rfl,rfl⟩
  refine ⟨?_,rfl⟩
  unfold bindCalls
  rw [match_.1,match_.2,unchanged]
  exact Allocation.built _ _ _ _

private def Reachable (p safety : Checked) :=
  ∀ q ∈ p.procs, Stable p q → ∃ at_ ∈ safety.procs, Gates at_ → Gates q

private theorem retains (p : Checked) : Reachable p p := fun q mem _ => ⟨q,mem,id⟩

private theorem uses {p safe : Checked}
    (prepared : AdmissionInstances.prepare p instances sources = .ok (safe,visits,origins)) : Reachable p safe := by
  unfold AdmissionInstances.prepare at prepared
  dsimp only at prepared
  split at prepared
  · have eq := (Prod.mk.inj (Except.ok.inj prepared)).1
    rw [←eq]; exact retains p
  simp only [pure_bind] at prepared
  obtain ⟨more,_,issued⟩ := Result.bind_ok prepared
  cases h : more.unzip
  rw [h] at issued
  have eq := (Prod.mk.inj (Except.ok.inj issued)).1
  rw [←eq]
  intro q mem no
  exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩),fun gates => (Stable.bind no instances).gates gates⟩

private theorem transported (ok : Admission.Safety unit safety visits) : Reachable unit.checked safety := by
  obtain ⟨xs,_,carry⟩ := ok
  split at carry
  · obtain ⟨_,prep⟩ := carry; exact uses prep
  rw [carry.1]; exact retains _

theorem safe_gates (stages : ∃ unit safety visits, unit.checked = p ∧ Admission.Safety unit safety visits ∧
      Admission.Authorized safety visits []) (mem : q ∈ p.procs) (stable : Stable p q) : Gates q := by
  obtain ⟨unit,safe,visits,rfl,path,table,_,inferred⟩ := stages
  obtain ⟨proc,seen,back⟩ := transported path q mem stable
  apply back
  intro i y n hit
  obtain ⟨used,_⟩ := inferred (enabled seen hit)
  exact used.gate_site seen hit

end ViveProofs.Typing.Producer.Protocol
