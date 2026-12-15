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

private theorem noChange (ok : (changes p q shared).contains i = false) :
    q.code.findIdx? (fun ins => (writes (loans p q.decl shared) ins).contains i) = none := by
  apply Array.findIdx?_eq_none_iff.mpr
  simpa [changes,Std.HashSet.contains_ofList,List.mem_flatMap] using ok

private theorem fromIndex (ok : permits (checked p arena) (n,i)) :
    ∃ q, (ScalarInputs.Forwarding.indexed p).find? n = some q ∧ (checkedSlots p q arena)[i]? = some true := by
  change ∃ q, p.proceduresByName[n]? = some q ∧ _
  rw [Checked.proceduresByName_eq]
  simp only [permits,checked,Checked.indexByName_eq] at ok
  change ((p.findProc? n).map _).any _ = true at ok
  cases hit : p.findProc? n with
  | none => rw [hit] at ok; contradiction
  | some q => rw [hit] at ok; exact ⟨q,rfl,beq_iff_eq.mp ok⟩

theorem verified (ok : (ScalarInputs.forwardingPlan p key (.indexed p)).all (permits (checked p arena))) :
    violation? (.indexed p) key arena = none := by
  unfold violation?
  apply List.findSome?_eq_none_iff.mpr
  rintro ⟨n,i⟩ reached
  obtain ⟨q,found,read⟩ := fromIndex (List.all_eq_true.mp ok _ reached)
  simp only [found,Option.get!_some,Id.run,pure]
  simp only [checkedSlots,Array.getElem?_mapIdx,List.getElem?_toArray] at read
  cases slot : q.decl.args[i]? with
  | none => simp [slot] at read
  | some s =>
    have real : q.decl.args[i]! = s := by simp [List.getElem!_eq_getElem?_getD,slot]
    by_cases h : (q.decl.isMethod || q.decl.nativeLeaf.isSome) = true
    · simp only [h,if_true] at read ⊢
      simp [slot] at read
      simp [real,read.1,read.2]
    · simp only [h,if_false] at read ⊢
      simp [slot] at read
      simp only [real,read.1,Bool.false_eq_true,if_false,noChange read.2]
      rfl

/-- The batch check preserves the whole result, including the first diagnostic. -/
theorem checkBatch_eq {p : Checked} (calls : ScalarInputs.Requests p) (q : CheckedProc)
    (input : Slot) (i : Nat) (used : Candidates) :
    checkBatch (.indexed p) calls.val (deferredIndex fun _ => checked p used.arenas) q input i used =
      check (.indexed p) q input i used := by
  rw [checkBatch,ite_eq_right_iff]
  intro ok
  simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
  have yes : review (.indexed p) q i used = none := by
    unfold review
    split
    · rfl
    · rename_i needed
      apply verified
      have covered := ok.2.resolve_left needed
      rw [calls.property] at covered
      rw [← ScalarInputs.Forwarded.plan_eq]
      exact covered
  simp [check,ok.1.1,yes,pure,Except.pure]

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
    ∀ q ∈ p.procs, ∀ i ∈ readPositions q.decl,
      ∃ s, q.decl.args[i]? = some s ∧ AdmittedRead p q i s := by
  unfold checkRequiredReadOnly Reader.withInputs at ok
  simp only [bind_pure] at ok
  obtain ⟨_,scan,_⟩ := bind_ok ok
  let asked := fun (q : CheckedProc) i => ∃ s, q.decl.args[i]? = some s ∧ AdmittedRead p q i s
  apply each (p := fun q => ∀ i ∈ readPositions q.decl, asked q i) scan
  intro q _ _ h
  obtain ⟨_,pass,h⟩ := bind_ok h
  cases h
  refine ⟨⟨_,rfl⟩,?_⟩
  obtain ⟨_,pass,_⟩ := bind_ok pass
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
    have prior := (StorageInputs.checkBatch_eq (⟨_,rfl⟩ : Requests p) q arg i
      (StorageInputs.candidates (.indexed p) q)).symm.trans storage
    apply StorageInputs.reviewed
    cases cause : StorageInputs.review (.indexed p) q i with
    | none => rfl
    | some why => simp [StorageInputs.check,owns,cause] at prior

end Vive.Core.ScalarInputs
