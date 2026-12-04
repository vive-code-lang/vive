-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Admission
import ViveProofs.Typing.Producer.Headers
import ViveProofs.Typing.Producer.Operands

/-! Extract the language-level read-only guarantees from the compiler’s
    validating pass, including every forwarded argument. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing ScalarInputs
open Reference.Typed (Monomorphic)

private theorem formal (slot : d.args[i]? = some s) : (env p d plan).ty i = s.ty := by
  have bound := (List.getElem?_eq_some_iff.mp slot).1
  simp [Env.ty,Env.slot,env,Proc.slots,getElem!_def,List.getElem?_append_left bound,slot]

theorem produced_store {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) : ScalarStores q := by
  intro j x v n y z use s slot
  obtain ⟨pc,bound,at_⟩ := List.getElem_of_mem use
  have hit : q.code[pc]? = some (.step (.byteStore j x v n) y z) := by
    exact Array.getElem?_eq_some_iff.mpr ⟨by simpa using bound,by simpa using at_⟩
  have impl : body q := by
    have size := produced_code ok member
    unfold CodeShape at size
    split at size
    · assumption
    simp [Array.isEmpty_iff.mp size] at hit
  obtain ⟨path,frame⟩ := Diagnostics.Sites.path ok member hit
  obtain ⟨r,orig,src,types,moved⟩ := frame.allocated hit
  have resolved := (raw_operands (plan := {}) ok frame impl (Names.produced ok member) src).remap types
  rw [←moved] at resolved
  rcases resolved with h | impossible
  · have ty : (env p q.decl {}).ty j = .mutbytes := h.1
    rw [formal slot] at ty
    rw [ty]
    rfl
  contradiction

theorem produced_scalar_scope {o : Admission.Origin} (ok : o.Produces input mode excluded p) (mono : Monomorphic p)
    (links : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)) : ScalarScope p := by
  refine ⟨fun q mem leaf => ok.concrete_body mem leaf (mono q mem),links,?_,fun _ h => produced_store ok h⟩
  intro q mem leaf
  have size := produced_code ok mem
  simpa [CodeShape,body,Option.isSome_iff_ne_none.mp leaf] using size

def guardedInputs (p : Checked) (plan : CallFrame.Plan) :=
  p.procs.flatMap fun q => Contracts.guarded (env p q.decl plan)

theorem guarded_shares (scope_ : ScalarScope p) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (required : checkRequiredReadOnly p = .ok ()) : Contracts.Shares p on (guardedInputs p plan) := by
  apply Contracts.Shares.collect
  intro seed h
  obtain ⟨q,member,loc⟩ := List.mem_flatMap.mp h
  exact (guarded_plan required distinct member loc).shares scope_

theorem check_guarded (ok : Vive.Core.check raw = .ok p) (mono : Monomorphic p) (plain : ScalarInputs.Direct p) :
    Contracts.Shares p on (guardedInputs p plan) := by
  obtain ⟨_,issued⟩ := check_bodies ok
  have scope_ := produced_scalar_scope issued mono (fun _ mem _ => issued.unlinked mem)
  obtain ⟨_,_,_,run⟩ := check_scanned ok plain
  exact guarded_shares scope_ (check_unique ok) run

end ViveProofs.Typing.Producer

