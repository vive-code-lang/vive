-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Admission
import Vive.Core.Check.Sharing.Inspect
import Vive.Core.Check.Sharing.Repeated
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

private theorem issued_operand {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) (hit : q.code[(pc : Nat)]? = some (.step op y n)) :
    Check.OperandScope.Resolved (env p q.decl {}) op := by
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
  exact resolved

theorem produced_store {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) : ScalarStores q := by
  intro j x v n y z use s slot
  obtain ⟨pc,bound,at_⟩ := List.getElem_of_mem use
  have hit : q.code[pc]? = some (.step (.byteStore j x v n) y z) := by
    exact Array.getElem?_eq_some_iff.mpr ⟨by simpa using bound,by simpa using at_⟩
  rcases issued_operand ok member hit with h | impossible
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

/-- Evidence needed only for positions sharing byte-bank storage. -/
def BankSharing (p : Checked) (on : String → Nat → Bool) :=
  ∀ q ∈ p.procs, ∀ pc : Nat, ∀ name ts args ws y z,
    q.code[pc]? = some (.step (.call name ts args ws) y z) →
    ∀ slot index, (slot,index) ∈ args.zipIdx → 1 < args.count slot → ((env p q.decl {}).ty slot).isByteView →
      ∃ held, (name,index) ∈ held ∧ Retains p on held

private theorem at_call {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (scope_ : ScalarScope p) (bank : BankSharing p on) (passed : Scanned p)
    (member : q ∈ p.procs) (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (seed : key ∈ repeated (.step (.call name ts args ws) y z)) :
    ∃ held, key ∈ held ∧ Retains p on held := by
  simp only [repeated] at seed
  split at seed <;> try contradiction
  rename_i manyArgs
  obtain ⟨⟨slot,index⟩,pos,eq⟩ := List.mem_filterMap.mp seed
  by_cases many : 1 < args.count slot <;> simp [many] at eq
  subst key
  rcases issued_operand ok member hit with typed | absent <;> try contradiction
  obtain ⟨_,callee,app⟩ := typed.1
  rcases app.repeated_type many with scalar | bytes
  · obtain ⟨_,len,done,_⟩ := passed
    obtain ⟨f,found,_⟩ := Option.map_eq_some'.mp callee
    have visible : ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isScalar := by
      rw [ValueInputs.body_type]
      cases read : q.decl.slots[slot]? <;> simpa [env,Env.ty,Env.slot,getElem!_def,read] using scalar
    exact (repeated_plan p done len member hit manyArgs pos many visible found).shares scope_
  exact bank q member pc name ts args ws y z hit slot index pos many bytes

theorem produced_shares {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (scope_ : ScalarScope p) (bank : BankSharing p on) (passed : Scanned p)
    (distinct : (p.procs.map (·.decl.name)).Nodup) : Contracts.Shares p on (sharedInputs p plan) := by
  apply Contracts.Shares.collect
  intro key h
  obtain ⟨q,mem,either⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp either with header | calls
  · obtain ⟨_,_,_,guard_⟩ := passed
    exact (guarded_plan guard_ distinct mem header).shares scope_
  obtain ⟨ins,loc,seed⟩ := List.mem_flatMap.mp calls
  obtain ⟨pc,bound,at_⟩ := List.getElem_of_mem loc
  have hit : q.code[pc]? = some ins :=
    Array.getElem?_eq_some_iff.mpr ⟨by simpa using bound,by simpa using at_⟩
  unfold repeated at seed
  split at seed <;> try contradiction
  exact at_call ok scope_ bank passed mem hit seed

theorem check_sharing (ok : Vive.Core.check raw = .ok p) (mono : Monomorphic p) (plain : ScalarInputs.Direct p)
    (bank : BankSharing p (fun _ _ => true)) : Sharing p plan := by
  obtain ⟨_,issued⟩ := check_bodies ok
  have scope_ := produced_scalar_scope issued mono (fun _ mem _ => issued.unlinked mem)
  exact produced_shares issued scope_ bank (check_scanned ok plain) (check_unique ok)

end ViveProofs.Typing.Producer

