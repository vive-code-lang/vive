-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.Resolve.Scalar
import Vive.Core.Result.Lists
import Vive.Core.Typing.Traversal

namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.floating (m : Matched d g) : Ensures (fun (i,p) => Typed g i (.fp p)) (d.float name) := by
  unfold OperandScope.float
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  simp only [m.ty]
  split
  · apply (ensures_pure _).mpr
    exact ⟨hi,by assumption⟩
  exact ensures_throw _

private theorem branches {p : Prop} [Decidable p] {a b : Result α}
    (yes : Ensures Q a) (no : Ensures Q b) : Ensures Q (if p then a else b) := by
  split <;> assumption

/-- Bit extraction reads the input precision. All other opcodes read
    the result precision before matching the operands. Keep the outer
    conditional separate so Lean only expands that token matcher once. -/
macro "scalarCases " read:tactic : tactic => `(tactic| (
  unfold resolveScalar
  apply branches
  case' yes =>
    split <;> try exact ensures_throw _
    $read
  case' no =>
    $read
    tokenCases
))

theorem Matched.scalars (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveScalar d name dst inputs) := by
  scalarCases (apply through m.floating; rintro ⟨i,p⟩ ⟨hi,ty⟩)
  all_goals typedReads m
    (OperandScope.float => apply through m.floating; rintro ⟨_,_⟩ ⟨_,_⟩)
  all_goals try split
  all_goals operandShape
  all_goals repeat' first | assumption | rfl | constructor
  all_goals simp_all only [Typing.Shape,Typing.Scalar,beq_iff_eq]
  exact Ne.symm (by assumption)

private theorem openedFloat (opened : openFloating d name dst inputs)
    (tag : FloatFn.ofName? name = some fn) (index : d.index dst = .ok i)
    (read : inputs.mapM (floatInput d fn) = .ok xs) :
    ((d.slot i).ty matches .var _) ∨
      (OpenArg.reads (xs.map floatArg)).any (fun j => (d.slot j).ty matches .var _) := by
  simp only [openFloating,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,index] at opened
  rcases opened.2 with target | ⟨op,head⟩
  · exact .inl target
  have reg : fn.wordInput = false := by rcases op with rfl|rfl <;> cases tag <;> rfl
  right
  cases inputs with
  | nil => contradiction
  | cons n ns =>
    cases access : d.index n with
    | error e => simp [access,Except.toOption] at head
    | ok j =>
      have hit : floatInput d fn n = .ok (.reg j) := by simp [floatInput,reg,access];rfl
      have pair := mapM_ok_iff.mp read
      cases xs with
      | nil => contradiction
      | cons a rest =>
        rw [List.map_cons,hit,List.map_cons] at pair
        cases Except.ok.inj (List.cons.inj pair).1
        apply List.any_eq_true.mpr
        exact ⟨j,by simp [OpenArg.reads,OpenArg.reg?,floatArg],by simpa [access] using head⟩

theorem typedFloating_cases (ok : typedFloating d name dst inputs = .ok op) :
    resolveScalar d name dst inputs = .ok op ∨
    ∃ fn i xs, d.index dst = .ok i ∧ inputs.mapM (floatInput d fn) = .ok xs ∧
      ((((d.slot i).ty matches .var _) ∨ (OpenArg.reads (xs.map floatArg)).any (fun j => (d.slot j).ty matches .var _)) ∧
        fn.accepts (d.slot i).ty ((xs.map floatArg).map (OpenArg.map fun j => (d.slot j).ty))) ∧
      op = .openScalar i (.floating fn) (xs.map floatArg) := by
  by_cases opened : openFloating d name dst inputs <;>
    simp only [typedFloating,opened,Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure] at ok
  case neg => exact .inl ok
  cases hit : FloatFn.ofName? name <;> simp only [hit] at ok
  · contradiction
  · rename_i fn
    obtain ⟨i,index,ok⟩ := bind_ok ok
    obtain ⟨xs,args,ok⟩ := bind_ok ok
    split at ok
    · exact .inr ⟨fn,i,xs,index,args,⟨openedFloat opened hit index args,by assumption⟩,(Except.ok.inj ok).symm⟩
    · contradiction

theorem Matched.typedFloats (m : Matched d g) : Ensures (Typing.HasOperands g) (typedFloating d name dst inputs) := by
  have concrete := m.scalars (name:=name) (dst:=dst) (inputs:=inputs)
  unfold Ensures at concrete ⊢
  intro op ok
  rcases typedFloating_cases ok with closed | ⟨fn,i,xs,index,args,allowed,rfl⟩
  · exact concrete _ closed
  refine ⟨?_,?_⟩
  · simpa only [Typing.Shape,m.ty] using allowed
  simp [Typing.Traversal.openScalar,List.forall_mem_append]
  rintro role j (⟨h,_⟩ | ⟨_,rfl⟩)
  · obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨x,origin,rfl⟩ := List.mem_map.mp mem
    cases x <;> cases eq
    obtain ⟨_,_,read⟩ := mapM_produced args origin
    unfold floatInput at read
    split at read
    · exact (m.word read).1
    obtain ⟨_,hit,eq⟩ := bind_ok read
    cases Except.ok.inj eq
    exact m.bound hit
  · exact m.bound index

theorem Matched.lane (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveLane d out op inputs) := by
  unfold resolveLane
  apply ensures_bind.mpr
  intro use _
  typedReads m
  operandShape
  all_goals repeat' first | assumption | rfl | constructor

end Vive.Core.Check.OperandScope
