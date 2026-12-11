-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Primitive
import ViveProofs.Optimization.Naming.Call
import Vive.Core.Typing.Positions.Assignments
import ViveProofs.Typing.Producer.Allocated

/-! A home untouched by the SSA inventory receives no assignments in the typing transition. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Producer.Allocated (slots)

/-- SSA and the typing transition clear exactly the same slots. -/
theorem cleanup_iff (d : Proc) (i : Nat) :
    i ∈ (Builder.cleanup d).get ↔ i < d.slots.length ∧ cleanSlot (env p d plan) i := by
  have target {s : Slot} {j : Nat} (hit : d.slots[j]? = some s) :
      ValueInputs.clearing d (s,j) = if cleanSlot (env p d plan) j then some j else none := by
    simp only [ValueInputs.clearing,ValueInputs.clearedSlot?,cleanSlot,Env.ty,Env.slot,env,List.getElem?_toArray,hit,Option.getD_some]
  change i ∈ d.slots.zipIdx.filterMap (ValueInputs.clearing d) ↔ _
  simp only [List.mem_filterMap,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨s,j⟩,hit,eq⟩
    rw [target hit] at eq
    split at eq <;> try contradiction
    cases Option.some.inj eq
    exact ⟨(List.getElem?_eq_some_iff.mp hit).1,by assumption⟩
  · rintro ⟨hi,yes⟩
    have hit := getElem?_pos d.slots i hi
    exact ⟨(d.slots[i],i),hit,by rw [target hit,if_pos yes]⟩

theorem Untouched.cleanup (safe : Untouched d calls retained pc (.step (.bank .cleanup) y n) i)
    (hi : i < d.slots.length) : ¬ cleanSlot (env p d plan) i := by
  intro yes
  apply safe.1 (.value .vacant)
  change (i,Definition.value Value.vacant) ∈ ((Builder.cleanup d).get.map (fun k => (k,Definition.value Value.vacant)))
  exact List.mem_map_of_mem ((cleanup_iff d i).mpr ⟨hi,yes⟩)

def Bound (calls : Signatures) (g : Env) :=
  ∀ n q, g.callee n = some q → calls.get! n = signature q ∧ Retained q

private theorem borrowed (h : Slot.sharedReferenceInput s) : s.ty.isBorrowed ∧ s.origins = none := by
  unfold Slot.sharedReferenceInput at h
  obtain ⟨both,ref_⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · split at ref_ <;> first | contradiction | (rename_i t eq; rw [eq]; rfl)
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp both).2

theorem Untouched.capture (safe : Untouched d calls (fun _ => []) pc (.step (.call name ts args wins) y n) i)
    (bound : Bound calls g) (q : Proc) (callee : g.callee name = some q) (mem : (i,s) ∈ args.zip q.args) :
    capture g q args i s ok = none := by
  obtain ⟨j,hi,hit⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_zip] at hit
  obtain ⟨l,r⟩ := Prod.mk.inj hit
  have size : j < args.length ∧ j < q.args.length := by rw [List.length_zip] at hi; omega
  have src := safe.call (j:=j) (by rw [getElem?_pos args j size.1,l])
  obtain ⟨states,keeps⟩ := bound _ _ callee
  have shared : s.sharedReferenceInput := by
    rw [states] at src
    simpa [getElem!_def,←Array.getElem?_toList,signature_toList,size.2,r] using src
  obtain ⟨loan,roots⟩ := borrowed shared
  have live := keeps.exit (r ▸ List.getElem_mem size.2) loan roots ok
  simp [Vive.Core.Typing.capture,live,formalRoots,origins,roots,loan]

private theorem call_result (safe : Untouched d calls (fun _ => []) pc (.step (.call name ts args wins) y n) i)
    (bound : Bound calls g) (ws) : (result g f (.call name ts args ws) ok)[i]? = f[i]? := by
  apply result_untouched
  intro v write
  simp only [updates] at write
  cases eq : g.callee name with
  | none =>
    simp only [eq,Option.getD_none] at write
    change (i,v) ∈ (args.zip ([] : List Slot)).filterMap _ at write
    simp at write
  | some q =>
    simp only [eq,Option.getD_some] at write
    obtain ⟨⟨k,s⟩,mem,cap⟩ := List.mem_filterMap.mp write
    obtain ⟨_,hit,pair⟩ := Option.map_eq_some'.mp cap
    cases pair
    rw [safe.capture bound q eq mem] at hit
    contradiction

private theorem cleanup_result (safe : Untouched d calls retained pc (.step (.bank .cleanup) y n) i)
    (hi : i < d.slots.length) : (result (env p d plan) f (.bank .cleanup) ok)[i]? = f[i]? := by
  apply result_untouched
  intro v mem
  cases ok <;> try contradiction
  obtain ⟨j,use_,eq⟩ := List.mem_map.mp mem
  cases eq
  exact safe.cleanup hi (List.mem_filter.mp use_).2

private theorem primitive_map (prim : Primitive op) (r : ReadMap) : Primitive (r.operation op) := by
  cases op <;> first | contradiction | trivial | skip
  case bank b | object b | protocol b | destination b | host b => cases b <;> trivial

private theorem primitive_result (prim : Primitive op) (no : ∀ k, (k,i) ∈ (operands op).1 → ¬ Changes k) :
    (result g f op ok)[i]? = f[i]? := by
  rcases result_at g f op ok i with kept | ⟨v,found,set⟩
  · exact kept
  clear found
  cases set <;> try contradiction
  case write mem | take mem | clear mem => exact (no _ mem trivial).elim

theorem Untouched.result (bound : Bound calls (env p d plan)) (hi : i < d.slots.length)
    (safe : Untouched d calls (fun _ => []) pc (.step op y n) i) (r : ReadMap) :
    (Vive.Core.Typing.result (env p d plan) f (r.operation op) ok)[i]? = f[i]? := by
  by_cases prim : Primitive op
  · apply primitive_result (primitive_map prim r)
    intro k mem change_
    rw [slots] at mem
    obtain ⟨⟨a,b⟩,former,pair⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    cases a <;> first | contradiction | exact safe.primitive prim former change_
  unfold Primitive at prim
  split at prim <;> try contradiction
  · rw [r.call]
    exact call_result safe bound _
  exact cleanup_result safe hi

end ViveProofs.Optimization.Naming
