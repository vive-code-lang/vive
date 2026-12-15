-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Producer
import Vive.Core.Check.Permissions
import Vive.Core.Check.OperandTypes.Objects
import Vive.Core.Requirements.Disposal

/-! Layout permissions for typed views in source or generated slots,
    and structural permissions when requirement inference can be skipped. -/
namespace Vive.Core
open Typing Result

namespace Check
private def ViewLayout (rs : List Record) (t : Ty) :=
  ∀ mut_ elem, t = .view mut_ elem → ∃ shape, ObjectShape.ofType rs elem = .ok shape

private theorem view_layout (done : checkSlotType p params t = .ok ()) : ViewLayout p.records t := by
  intro mut_ elem eq
  subst t
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,checked,_⟩ := bind_ok done
  obtain ⟨_,built,_⟩ := bind_ok checked
  exact ⟨_,built⟩

private theorem added (done : checkIssued p d xs = .ok ()) (mem : s ∈ xs) : ViewLayout p.records s.ty := by
  unfold checkIssued at done
  split at done
  · rename_i empty
    simp [List.isEmpty_iff.mp empty] at mem
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  have ok := forM_ok done mem
  exact view_layout (of_mapError ok)

private def Views (rs : List Record) (d : Proc) := ∀ s ∈ d.slots, ViewLayout rs s.ty
private theorem frame_views : Views rs (Signature.frame d) ↔ Views rs d := by
  have map_ : (Signature.frame d).slots = d.slots.map Signature.descriptor := by
    simp [Signature.frame,Proc.slots]
  simp only [Views,map_,List.forall_mem_map]
  rfl

end Check

open Check

private theorem Admission.Origin.Produces.views {o : Admission.Origin} (ok : o.Produces program mode p) (mem : q ∈ p.procs) :
    Check.Views p.records q.decl := by
  obtain ⟨d,member,b,resolve,same⟩ := ok.frame mem
  obtain ⟨extended,xs,head,tail,issued,ct,ls⟩ := resolveBody_issued resolve
  have shape := same.signature_frame.trans (Signature.frame_eq ct ls)
  rw [←frame_views,shape,frame_views]
  have sources := ok.declarations
  have rs : o.raw.records = p.records := by rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  rw [rs] at sources
  have prior : Views o.source.records d := fun s hs =>
    view_layout ((local_decl (declaration_local sources member)).2 s hs)
  have keep : Views o.source.records extended := by
    intro s hs
    have args : extended.args = d.args := by exact (show (Admission.contract extended).args = (Admission.contract d).args from congrArg Proc.args head)
    simp only [Proc.slots,args,tail,List.mem_append] at hs
    rcases hs with arg | loc | more
    · exact prior s (List.mem_append_left _ arg)
    · exact prior s (List.mem_append_right _ loc)
    exact added issued more
  intro s h w elem type_
  obtain ⟨x,run⟩ := keep s h w elem type_
  rw [ObjectShape.ofType_lookup (declaration_lookup sources)] at run
  exact ⟨x,run⟩


private theorem slotType (mem : s ∈ d.slots) (sig : Signature (env p d plan)) : SlotType p.records d.params s.ty := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
  exact (sig.2.2.2.2.2.2.2 (s,i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa [env] using hi))).1

theorem Admission.Origin.Produces.declaration_permits {o : Admission.Origin} (ok : o.Produces program mode p)
    (disabled : Requirements.needsInference p = false) (headers : ∀ q ∈ p.procs, Requirements.Header p.records q)
    (mem : q ∈ p.procs) (h : v ∈ declaredUses (env p q.decl plan)) : Requirements.Valid p.records v.1 v.2 := by
  simp only [declaredUses,env,List.toList_toArray] at h
  obtain ⟨s,slot,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with forget | rest
  · split at forget <;> try contradiction
    cases List.mem_singleton.mp forget
    exact (headers _ mem).forget _ slot (by assumption)
  split at rest <;> try contradiction
  · rename_i flag t type_
    cases List.mem_singleton.mp rest
    obtain ⟨shape,has⟩ := ok.views mem s slot flag t type_
    simp [Requirements.Valid,Duty.property,Requirements.Property.parameters,has,Except.toOption]
  have w : Requirements.hasWorkers p = false := by simpa [Requirements.needsInference] using (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp disabled).1).2
  have region := List.any_eq_false.mp w q mem
  split at rest <;> simp_all

theorem Requirements.no_gate {pc : Nat} (off : Requirements.needsInference p = false) (member : q ∈ p.procs) :
    q.code[pc]? ≠ some (.step .joinStart y n) := by
  have w : hasWorkers p = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp off).1).2
  have rg := List.any_eq_false.mp w q member
  simp at rg
  have f := rg.1.1.1
  simp only [Parallel.hasGate,Array.any_eq_false] at f
  intro found
  obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp found
  have never := f pc inside
  rw [eq] at never
  contradiction

theorem Requirements.disposal (off : Requirements.needsInference p = false) (admitted : Nominals.Admitted p.records)
    (fields : ∀ r ∈ p.records, Nominal p.records r)
    (sig : Signature (env p q.decl plan)) (mem : q ∈ p.procs) (i : Nat) :
    Valid p.records .dispose ((env p q.decl plan).ty i) := by
  unfold Env.ty Env.slot
  cases hit : (env p q.decl plan).slots[i]? with
  | none => rfl
  | some s =>
    have inside : s ∈ q.decl.slots := by simpa [env] using Array.mem_of_getElem? hit
    exact Disposal.dispose_when_disabled off admitted fields mem inside (slotType inside sig)

theorem Admission.Retains.forget (valid : Admission.Retains rs s) (may : forgettable s) : Requirements.Valid rs .forget s.ty := by
  unfold forgettable at may
  rcases Bool.or_eq_true_iff.mp may with pre | plain
  · rcases Bool.or_eq_true_iff.mp pre with allowed | scalar
    · exact valid allowed
    cases h : s.ty <;> rw [h] at scalar <;> first | contradiction | rfl
  cases h : s.ty <;> rw [h] at plain <;> first | contradiction | rfl

theorem Requirements.Header.clear (header : Requirements.Header p.records q)
    (ok : Local (env p q.decl plan) pt (.step (.clear i) y z)) :
    Requirements.Valid p.records .forget ((env p q.decl plan).ty i) := by
  let g := env p q.decl plan
  cases ok with
  | step _ read_ =>
    have effect := (read_.2.1 (.clear,i) (by exact .head _)).1
    have forget : forgettable (g.slot i) := (effect.resolve_left (by simp)).1
    unfold Env.ty Env.slot
    cases hit : (env p q.decl plan).slots[i]? with
    | none => rfl
    | some s =>
      have inside : s ∈ q.decl.slots := by simpa [env] using Array.mem_of_getElem? hit
      exact Admission.Retains.forget (header.forget _ inside) (by simpa [Env.slot,g,hit] using forget)

theorem Requirements.disabled_params (off : Requirements.needsInference p = false) (mem : q ∈ p.procs) : q.decl.params = [] := by
  simp [needsInference] at off
  exact off.1.1.2 q mem

theorem Requirements.disabled_call (off : Requirements.needsInference p = false)
    (signatures : ∀ q ∈ p.procs, Signature (env p q.decl plan)) :
    usedBy (env p d plan) (.call name ts xs ws) = [] := by
  dsimp only [usedBy,env,Env.callee]
  cases hit : p.findProc? name with
  | none => rfl
  | some q =>
    have member := (findDecl?_member hit).1
    have bound := (signatures q member).2.2.2.1
    change ∀ n ∈ q.decl.boundNames, n ∈ q.decl.params at bound
    rw [disabled_params off member] at bound
    have empty := List.eq_nil_iff_forall_not_mem.mpr (fun n mem => List.not_mem_nil (bound n mem))
    have none : q.decl.bounds = [] := List.map_eq_nil_iff.mp empty
    simp [none]

/-- Without the extra admission graph, every directly parameterized read
    already has a forwarding certificate on the original graph. -/
theorem Checked.abstract_read_only {p : Checked} (ok : p.needsLogicalInstances = false)
    (mem : q ∈ p.procs) (generic : q.decl.params ≠ []) (requested : i ∈ q.decl.requiredReadOnly)
    (hit : q.decl.args[i]? = some s) (ty : s.ty = .var n) : ScalarInputs.preserves p q i (.indexed p) := by
  unfold Checked.needsLogicalInstances at ok
  have no := List.any_eq_false.mp (Bool.or_eq_false_iff.mp ok).1 q mem
  have generic : q.decl.params.isEmpty = false := by simp [generic]
  simp only [generic,Bool.not_false,Bool.true_and,Bool.or_eq_true,not_or] at no
  apply ScalarInputs.template_preserves
  cases held : ScalarInputs.templateRead p q i (.indexed p)
  · exact (no.2 (List.any_eq_true.mpr ⟨i,requested,by simp [hit, ty, held]⟩)).elim
  · rfl

theorem Checked.no_logical_instances {p : Checked} (mono : ∀ q ∈ p.procs, q.decl.params = []) :
    p.needsLogicalInstances = false := by
  simp only [Checked.needsLogicalInstances, Bool.or_eq_false_iff, List.any_eq_false]
  constructor <;> intro q mem <;> simp [mono q mem]

end Vive.Core

