-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Candidates
import Vive.Core.Check.Sharing.Guarded

/-! Each previously inspected scalar argument supplies the certificate
    for a later use of the same formal, including another caller. -/
namespace Vive.Core.ScalarInputs
open Result Typing

private def Established (p : Checked) (key : Formal) :=
  ∀ q, p.findProc? key.1 = some q → ReadPlan p key

private theorem required (done : problemAt loc (requireReadOnly (Forwarding.indexed p)
    p.proceduresByName[n]! i why) = .ok ()) : Established p (n,i) := by
  intro q found
  have hit := of_mapError done
  unfold requireReadOnly at hit
  split at hit <;> try contradiction
  rename_i good
  have byName : p.proceduresByName[n]? = some q := (Contracts.indexed _ _).trans found
  simp only [getElem!_def,byName] at good
  have eq := (findDecl?_member found).2
  change q.decl.name = n at eq
  rw [←eq]
  exact accepts_plan (by rw [eq]; exact found) (indexed_lookup p) good

private theorem maintaining {step : α → β → Result (ForInStep β)} {xs : List α}
    (P : β → Prop) (Q : α → Prop) (done : forIn xs init step = .ok out) (start : P init)
    (one : ∀ x prev ack, P prev → step x prev = .ok ack → ∃ next, ack = .yield next ∧ P next ∧ Q x) :
    P out ∧ ∀ x ∈ xs, Q x := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil] at done
    cases done
    exact ⟨start,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨ack,h,done⟩ := bind_ok done
    obtain ⟨_,rfl,ok,spec⟩ := one _ _ _ start h
    obtain ⟨final_,later⟩ := ih done ok
    exact ⟨final_,List.forall_mem_cons.mpr ⟨spec,later⟩⟩

private abbrev State := MProd (Std.HashSet BankEffects.Formal) (Std.HashSet Formal)

private def Known (p : Checked) (state : State) :=
  ∀ key ∈ state.2, Established p key

private theorem remember (old : Known p ⟨shared,seen⟩) (ok : Established p key) :
    Known p ⟨shared,seen.insert key⟩ := by
  intro i h
  rcases Std.HashSet.mem_insert.mp h with same | mem
  · exact eq_of_beq same ▸ ok
  exact old _ mem

private def Required (p : Checked) (slots : Array Slot) (name : String) (arg : Nat × Nat) :=
  slots[arg.1]!.ty.isByteView = false → Established p (name,arg.2)

private abbrev Candidate := Nat × ProcInstance × List Nat
private def Site (p : Checked) (slots : Array Slot) (first : Nat) (c : Candidate) :=
  ∀ arg ∈ candidateArguments slots first c.2.2, Required p slots c.2.1.name arg

private def length (d : Proc) := d.args.length + d.locals.length

private def Each (p : Checked) (pair : CheckedProc × Proc) :=
  let first := length pair.2
  let q := pair.1
  ∀ call ∈ candidateCalls q (length q.decl) first, Site p (ValueInputs.bodyScope q.decl).slots.toArray first call

private theorem inspected (ok : checkCalls p sources = .ok ()) :
    ∀ pair ∈ p.procs.zip sources, Each p pair := by
  unfold checkCalls at ok
  simp only [bind_pure] at ok
  obtain ⟨_,outer,_⟩ := bind_ok ok
  exact (maintaining (Known p) (Each p) outer (by simp [Known]) (by
    rintro ⟨q,src⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateCalls q (q.decl.args.length + q.decl.locals.length) (src.args.length + src.locals.length)).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Each,length,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,calls,h⟩ := bind_ok h
    cases h
    let slots := (ValueInputs.bodyScope q.decl).slots.toArray
    let first := length src
    refine ⟨_,rfl,maintaining (Known p) (Site p slots first) calls initial ?_⟩
    rintro ⟨pc,inst,args⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateArguments (ValueInputs.bodyScope q.decl).slots.toArray (src.args.length + src.locals.length) args).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Site,slots,first,length,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,args,h⟩ := bind_ok h
    cases h
    refine ⟨_,rfl,maintaining (Known p) (Required p slots inst.name) args initial ?_⟩
    rintro ⟨slot,i⟩ ⟨shared,seen⟩ state initial h
    split at h
    · rename_i bytes
      have impossible : Required p slots inst.name (slot,i) := fun no => Bool.noConfusion (bytes.symm.trans no)
      split at h
      · cases h
        exact ⟨_,rfl,initial,impossible⟩
      split at h
      · cases h
        exact ⟨_,rfl,initial,impossible⟩
      obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨_,_,h⟩ := bind_ok h
      cases h
      exact ⟨_,rfl,initial,impossible⟩
    split at h
    · rename_i cached
      cases h
      exact ⟨_,rfl,initial,fun _ => initial _ (Std.HashSet.mem_iff_contains.mpr cached)⟩
    obtain ⟨_,call,h⟩ := bind_ok h
    cases h
    have fresh := required call
    exact ⟨_,rfl,remember initial fresh,fun _ => fresh⟩)).2


private theorem paired (len : xs.length = (ys : List β).length) (hin : x ∈ (xs : List α)) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hin
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      rcases List.mem_cons.mp hin with rfl | later
      · exact ⟨b,by simp⟩
      obtain ⟨y,got⟩ := ih (Nat.succ.inj len) later
      exact ⟨y,by simp [got]⟩

theorem repeated_plan (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (repeat_ : ¬args.Nodup) (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot)
    (scalar : ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isScalar)
    (target : p.findProc? name = some f) : ReadPlan p (name,index) := by
  obtain ⟨src,mem⟩ := paired len member
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  have calls := inspected scan (q,src) mem
  have selected := calls _ (repeated_candidate hit repeat_)
  have present : (slot,index) ∈ candidateArguments slots (length src) args := by
    simp only [candidateArguments,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true]
    exact ⟨pos,.inr ⟨.inl scalar,decide_eq_true many⟩⟩
  have safe : slots[slot]!.ty.isByteView = false := by
    change slots[slot]!.ty.isScalar = true at scalar
    cases eq : slots[slot]!.ty <;> rw [eq] at scalar <;> first | rfl | contradiction
  exact selected _ present safe f target

end Vive.Core.ScalarInputs
