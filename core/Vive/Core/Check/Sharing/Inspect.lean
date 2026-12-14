-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.BankPlan
import Vive.Core.Check.Sharing.Candidates
import Vive.Core.Check.Sharing.Guarded

/-! Each previously inspected argument supplies the certificate
    for a later use of the same formal, including another caller. -/
namespace Vive.Core.ScalarInputs
open Result Typing

private def Established (p : Checked) (key : Formal) :=
  ∀ q, p.findProc? key.1 = some q → ReadPlan p key

private theorem required (done : problemAt loc (requireReadOnly (Forwarding.indexed p)
    cache p.proceduresByName[n]! share i why) = .ok ()) : Established p (n,i) := by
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
  apply accepts_plan (by rw [eq]; exact found) (indexed_lookup p)
  simpa using good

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
  (∀ key ∈ state.2, Established p key) ∧ BankEffects.Closed p state.1

private theorem remember (old : Known p ⟨shared,seen⟩) (ok : Established p key) :
    Known p ⟨shared,seen.insert key⟩ := by
  refine ⟨?_,old.2⟩
  intro i h
  rcases Std.HashSet.mem_insert.mp h with same | mem
  · exact eq_of_beq same ▸ ok
  exact old.1 _ mem

private def Required (p : Checked) (caller : Proc) (slots : Array Slot) (inst : ProcInstance) (arg : Nat × Nat) :=
  if slots[arg.1]!.ty.isView then
    BankEffects.needsSelection p caller inst.types = false → BankEffects.Plan p (inst,arg.2)
  else if slots[arg.1]!.ty.owns then
    let target := p.proceduresByName[inst.name]!
    arg.2 ∈ target.decl.requiredReadOnly ∨ StorageInputs.ReadPlan (.indexed p) target arg.2
  else Established p (inst.name,arg.2)

private abbrev Candidate := Nat × ProcInstance × List Nat
private def Site (p : Checked) (caller : Proc) (slots : Array Slot) (first : Nat) (c : Candidate) :=
  ∀ arg ∈ candidateArguments slots first c.2.2, Required p caller slots c.2.1 arg

private def Each (p : Checked) (pair : CheckedProc × Proc) :=
  let first := pair.2.slotCount
  let q := pair.1
  ∀ call ∈ candidateCalls q q.decl.slotCount first, Site p q.decl (ValueInputs.bodyScope q.decl).slots.toArray first call

private theorem inspected (ok : checkCalls p sources = .ok ()) :
    ∀ pair ∈ p.procs.zip sources, Each p pair := by
  unfold checkCalls at ok
  simp only [bind_pure] at ok
  obtain ⟨_,outer,_⟩ := bind_ok ok
  exact (maintaining (Known p) (Each p) outer (by simp [Known,BankEffects.Closed]) (by
    rintro ⟨q,src⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateCalls q q.decl.slotCount src.slotCount).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Each,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,calls,h⟩ := bind_ok h
    cases h
    let slots := (ValueInputs.bodyScope q.decl).slots.toArray
    let first := src.slotCount
    refine ⟨_,rfl,maintaining (Known p) (Site p q.decl slots first) calls initial ?_⟩
    rintro ⟨pc,inst,args⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateArguments (ValueInputs.bodyScope q.decl).slots.toArray src.slotCount args).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Site,slots,first,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,args,h⟩ := bind_ok h
    cases h
    refine ⟨_,rfl,maintaining (Known p) (Required p q.decl slots inst) args initial ?_⟩
    rintro ⟨slot,i⟩ ⟨shared,seen⟩ state initial h
    split at h
    · rename_i view
      change slots[slot]!.ty.isView = true at view
      simp only [Required,view,if_true]
      split at h
      · rename_i defer
        cases h
        exact ⟨_,rfl,initial,fun known => Bool.noConfusion (defer.symm.trans known)⟩
      split at h
      · rename_i cached
        cases h
        exact ⟨_,rfl,initial,fun _ => ⟨shared,Std.HashSet.mem_iff_contains.mpr cached,initial.2⟩⟩
      obtain ⟨_,trace,h⟩ := bind_ok h
      obtain ⟨_,insert,h⟩ := bind_ok h
      cases h
      have found := of_mapError (of_mapError trace)
      obtain ⟨closed,plan⟩ := initial.2.extend found insert
      exact ⟨_,rfl,⟨initial.1,closed⟩,fun _ => plan⟩
    rename_i ordinary
    change ¬slots[slot]!.ty.isView = true at ordinary
    simp only [Required,ordinary,if_false]
    split at h
    · rename_i owner
      change slots[slot]!.ty.owns = true at owner
      simp only [owner,if_true]
      split at h <;> try contradiction
      rename_i requested
      cases h
      refine ⟨_,rfl,initial,?_⟩
      simp only [StorageInputs.acceptsCopy,Bool.or_eq_true,List.contains_iff_mem,
        Bool.and_eq_true,Option.isNone_iff_eq_none] at requested
      exact requested.imp_right fun ok => StorageInputs.reviewed ok.2
    rename_i value
    change ¬slots[slot]!.ty.owns = true at value
    simp only [value,if_false]
    split at h
    · rename_i cached
      cases h
      exact ⟨_,rfl,initial,initial.1 _ (Std.HashSet.mem_iff_contains.mpr cached)⟩
    obtain ⟨_,call,h⟩ := bind_ok h
    cases h
    have fresh := required call
    exact ⟨_,rfl,remember initial fresh,fresh⟩)).2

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

private theorem repeated_checked (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (repeat_ : ¬args.Nodup) (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot)
    (sort : ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isScalar ∨
      ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isView) :
    Required p q.decl (ValueInputs.bodyScope q.decl).slots.toArray ⟨name,ts⟩ (slot,index) := by
  obtain ⟨src,mem⟩ := paired len member
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  have calls := inspected scan (q,src) mem
  have selected := calls _ (repeated_candidate hit repeat_)
  have present : (slot,index) ∈ candidateArguments slots src.slotCount args := by
    simp only [candidateArguments,withRepeatedSlots,repeatedSlots,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true]
    exact ⟨pos,.inr ⟨sort,decide_eq_true many⟩⟩
  exact selected _ present

theorem repeated_plan (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (repeat_ : ¬args.Nodup) (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot)
    (scalar : ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isScalar)
    (target : p.findProc? name = some f) : ReadPlan p (name,index) := by
  have accepted := repeated_checked p scan len member hit repeat_ pos many (.inl scalar)
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  have safe : slots[slot]!.ty.isView = false ∧ slots[slot]!.ty.owns = false := by
    change slots[slot]!.ty.isScalar = true at scalar
    cases eq : slots[slot]!.ty <;> rw [eq] at scalar <;> first | exact ⟨rfl,rfl⟩ | contradiction
  change Required p q.decl slots _ _ at accepted
  simp only [Required,safe.1,safe.2,Bool.false_eq_true,if_false] at accepted
  exact accepted f target

theorem repeated_bank (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (repeat_ : ¬args.Nodup) (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot)
    (view : ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty.isView)
    (ready : BankEffects.needsSelection p q.decl ts = false) : BankEffects.Plan p (⟨name,ts⟩,index) := by
  have accepted := repeated_checked p scan len member hit repeat_ pos many (.inr view)
  simp only [Required,view,if_true] at accepted
  exact accepted ready

end Vive.Core.ScalarInputs
