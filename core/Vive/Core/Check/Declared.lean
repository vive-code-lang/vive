-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declarations
import Vive.Core.Check.Names
import Vive.Core.Typing.Operands

/-! Facts established before elaboration of any local body. -/

namespace Vive.Core.Check

open Result

theorem atSource_ok (hit : atSource loc run = .ok x) : run = .ok x := by
  cases run <;> first | contradiction | exact hit

theorem forM_ok {xs : List α} {validate : α → Result Unit}
    (done : xs.forM validate = .ok ()) (hit : x ∈ xs) : validate x = .ok () := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change forM (y :: ys) validate = _ at done
    rw [List.forM_cons] at done
    obtain ⟨_,first,rest⟩ := bind_ok done
    rcases List.mem_cons.mp hit with rfl | member
    · exact first
    exact ih rest member

theorem declaration_local (done : checkDeclarations p locals concrete = .ok rs) (hit : d ∈ locals.getD p.procs) :
    checkLocal p concrete d = .ok () := by
  unfold checkDeclarations at done
  repeat' first
    | obtain ⟨_,ok,done⟩ := bind_ok done
    | split at done
  all_goals
    have checked := forM_ok (x := d) ok hit
    rwa [SlotChecks.eq_direct (RecordScope.slotChecks _ _)] at checked

theorem declaration_no_call_loan (done : checkDeclarations p locals false = .ok rs) (hit : d ∈ locals.getD p.procs) :
    ∀ l ∈ d.body, l.callLoanAction = false := by
  obtain ⟨_,source,_⟩ := bind_ok (declaration_local done hit)
  unfold checkCallLoanSource at source
  have no : d.body.find? Line.callLoanAction = none := by
    cases h : d.body.find? Line.callLoanAction
    · rfl
    simp [h] at source
  simpa using Array.find?_eq_none.mp no

theorem local_decl (hit : checkLocal p concrete d = .ok ()) :
    checkDecl p d concrete = .ok () ∧ ∀ s ∈ d.slots, checkSlotType p d.params s.ty = .ok () := by
  unfold checkLocal at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  split at hit <;> try simp only [pure_bind] at hit
  case' h_1 => obtain ⟨_,_,hit⟩ := bind_ok hit
  all_goals
    obtain ⟨_,decl,work⟩ := bind_ok hit
    obtain ⟨_,_,work⟩ := bind_ok work
    refine ⟨atSource_ok decl,fun s h => ?_⟩
    have slot := forM_ok work h
    exact atSource_ok slot

theorem decl_slots (checked : checkDecl p d concrete = .ok ()) : checkSlotDeclarations p d = .ok () := by
  iterate 4 obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,slot,_⟩ := bind_ok checked
  exact slot

theorem checked_callback (done : checkDecl p d mode = .ok ()) : checkCallbackHeader p d = .ok () := by
  unfold checkDecl at done
  repeat' first | exact done | obtain ⟨_,_,done⟩ := bind_ok done | split at done | contradiction

private theorem callback_arity (done : Foreign.checkCallbackArity d ts = .ok ()) : ts.length = d.params.length := by
  unfold Foreign.checkCallbackArity at done
  split at done <;> first | contradiction | exact (beq_iff_eq.mp (by assumption)).symm

theorem declaration_callback (ok : checkDeclarations p locals mode = .ok rs)
    (mem : d ∈ locals.getD p.procs) (callback : d.callback = some (n,ts)) :
    ∃ target, findProc p n = .ok target ∧ ts.length = target.params.length := by
  have checked := checked_callback (local_decl (declaration_local ok mem)).1
  simp only [checkCallbackHeader,callback] at checked
  obtain ⟨target,read,checked⟩ := bind_ok checked
  refine ⟨target,read,?_⟩
  split at checked
  · obtain ⟨_,_,checked⟩ := bind_ok checked
    obtain ⟨_,_,checked⟩ := bind_ok checked
    obtain ⟨_,arity,_⟩ := bind_ok checked
    exact callback_arity arity
  exact callback_arity checked

theorem declaration_callback_types (ok : checkDeclarations p locals mode = .ok rs)
    (mem : d ∈ locals.getD p.procs) (callback : d.callback = some (name,ts)) (provider : (d.foreignSymbol.isSome || d.isRegion) = true) :
    ∀ t ∈ ts, Typing.Formed (findDecl? p.records Record.name) d.params false t := by
  have checked := checked_callback (local_decl (declaration_local ok mem)).1
  simp only [checkCallbackHeader,callback,provider,if_true] at checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,checked,_⟩ := bind_ok checked
  exact fun _ h => (validType_iff ..).mp (forM_ok checked h)

theorem declaration_slots_distinct (checked : checkDeclarations p locals mode = .ok rs) (local_ : d ∈ locals.getD p.procs) :
    (d.slots.map (·.name)).Nodup := by
  have h := (local_decl (declaration_local checked local_)).1
  unfold checkDecl at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,names,_⟩ := bind_ok h
  exact Identifier.distinct_iff.mp names

theorem declaration_args_distinct (checked : checkDeclarations p locals mode = .ok rs) (local_ : d ∈ locals.getD p.procs) :
    (d.args.map (·.name)).Nodup := by
  have names := declaration_slots_distinct checked local_
  rw [Proc.slots,List.map_append] at names
  exact (List.pairwise_append.mp names).1

theorem method_parameter (done : checkDecl p d concrete = .ok ()) (leaf : d.nativeLeaf = none)
    (method : d.isMethod) : d.params.isEmpty = false := by
  unfold checkDecl at done
  simp only [Proc.foreignSymbol,leaf,method,Bool.false_eq_true,if_true,if_false,pure_bind] at done
  repeat' obtain ⟨_,_,done⟩ := bind_ok done
  split at done <;> try contradiction
  rename_i h
  exact Bool.eq_false_iff.mpr (fun e => h (Bool.or_eq_true_iff.mpr (.inl e)))

private theorem host_record (hit : (do
    let r ← requireRecord n (findDecl? rs Record.name n)
    unless r.isHostView do throw err : Result Unit) = .ok ()) :
    Typing.Found (findDecl? rs Record.name n) (·.isHostView = true) := by
  obtain ⟨r,h,view⟩ := bind_ok hit
  refine ⟨r,requireRecord_iff.mp h,?_⟩
  split at view <;> first | assumption | contradiction

theorem host_type (hit : checkHostKind (findDecl? rs Record.name) kind = .ok ()) : Typing.SlotType rs params (.host kind) := by
  unfold checkHostKind at hit
  split at hit <;> first | trivial | exact host_record hit

theorem slot_type (hit : checkSlotType p params ty = .ok ()) : Typing.SlotType p.records params ty := by
  cases ty
  case slice elem => cases elem <;> first | trivial | exact (validType_iff ..).mp hit
  all_goals first
    | trivial
    | exact (validType_iff ..).mp hit
    | exact host_type hit
    | obtain ⟨_,valid,_⟩ := bind_ok hit; exact (validType_iff ..).mp valid

theorem declaration_type (done : checkDeclarations p locals concrete = .ok rs)
    (hit : d ∈ locals.getD p.procs) (slot : s ∈ d.slots) : Typing.SlotType p.records d.params s.ty :=
  slot_type ((local_decl (declaration_local done hit)).2 _ slot)

end Vive.Core.Check
