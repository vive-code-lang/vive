-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs
import Vive.Core.Result.Lists

namespace Vive.Core.StorageInputs
open ScalarInputs
variable {p : Checked} {ctx : Forwarding p}

private theorem covered (pass : violation? ctx key = none)
    (used : (name,j) ∈ forwardingPlan p key ctx) (found : ctx.find? name = some q)
    (body : !q.decl.isMethod && q.decl.nativeLeaf.isNone) :
    ∀ ins ∈ q.code, j ∉ writes (loans p q.decl) ins := by
  unfold violation? at pass
  have ok := List.findSome?_eq_none_iff.mp pass _ used
  simp only [found,Option.get!_some,Id.run,pure] at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at body
  simp only [body.1,body.2,Option.isSome_none,Bool.false_or,Bool.false_eq_true,if_false] at ok
  cases pc : q.code.findIdx? (fun ins => (writes (loans p q.decl) ins).contains j) with
  | some n => rw [pc] at ok; split at ok <;> contradiction
  | none =>
    intro ins hi
    simpa using (Array.findIdx?_eq_none_iff.mp pc ins hi)

/-- The local walk discharges an input with no direct write and no
    forwarding to an undeclared position. Otherwise the checker walks
    the forwarding plan and checks each available body. -/
def ReadPlan (ctx : Forwarding p) (q : CheckedProc) (i : Nat) : Prop :=
    (∀ ins ∈ q.code, i ∉ uses ctx (loans p q.decl) ins) ∨
    (∀ name j target, (name,j) ∈ forwardingPlan p (q.decl.name,i) ctx →
       ctx.find? name = some target → (!target.decl.isMethod && target.decl.nativeLeaf.isNone) →
       ∀ ins ∈ target.code, j ∉ writes (loans p target.decl) ins)

theorem reviewed (pass : review ctx q i = none) : ReadPlan ctx q i := by
  unfold ReadPlan
  unfold review at pass
  split at pass
  · rename_i safe
    left
    simp only [candidates,deferredIndex,Thunk.get] at safe
    split at safe <;> try contradiction
    simp only [Option.any_some,Bool.not_eq_true',Std.HashSet.contains_ofList] at safe
    intro ins hi hm
    have : i ∈ q.code.toList.flatMap (uses ctx (loans p q.decl)) := List.mem_flatMap.mpr ⟨ins,Array.mem_toList.mpr hi,hm⟩
    simp [this] at safe
  · exact .inr (fun _ _ _ used found body => covered pass used found body)

end Vive.Core.StorageInputs

namespace Vive.Core.ScalarInputs
open Result

structure AdmittedRead (p : Checked) (q : CheckedProc) (i : Nat) (s : Slot) : Prop where
  live : s.live
  scalar : s.ty.isScalar → acceptsReadOnly p q i (.indexed p)
  storage : s.ty.owns → StorageInputs.ReadPlan (.indexed p) q i

/-- Every request identifies a live input and passes the preservation
    test for that input's kind. -/
theorem admittedReads (ok : checkRequiredReadOnly p = .ok ()) :
    ∀ q ∈ p.procs, ∀ i ∈ q.decl.requiredReadOnly,
      ∃ s, q.decl.args[i]? = some s ∧ AdmittedRead p q i s := by
  unfold checkRequiredReadOnly at ok
  simp only [bind_pure] at ok
  obtain ⟨_,scan,_⟩ := bind_ok ok
  let asked := fun (q : CheckedProc) i => ∃ s, q.decl.args[i]? = some s ∧ AdmittedRead p q i s
  apply each (p := fun q => ∀ i ∈ q.decl.requiredReadOnly, asked q i) scan
  intro q _ _ h
  obtain ⟨_,pass,h⟩ := bind_ok h
  cases h
  refine ⟨⟨_,rfl⟩,?_⟩
  apply each (p := asked q) pass
  intro i _ _ h
  split at h <;> try contradiction
  rename_i arg found
  rw [List.getElem?_toArray] at found
  split at h <;> try contradiction
  rename_i live
  simp only [pure_bind] at h
  obtain ⟨_,storage,h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i scalar
  cases h
  refine ⟨⟨_,rfl⟩,arg,found,live,?_,?_⟩
  · intro yes
    simpa [yes] using scalar
  · intro owns
    apply StorageInputs.reviewed
    cases cause : StorageInputs.review (.indexed p) q i with
    | none => rfl
    | some why => simp [StorageInputs.check,owns,cause] at storage

end Vive.Core.ScalarInputs
