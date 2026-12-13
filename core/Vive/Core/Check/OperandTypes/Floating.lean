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

private theorem numeric_bound (m : Matched d g) (ok : numericOperand d n = .ok (.reg i)) :
    i < g.slots.size := by
  obtain ⟨_,_,read⟩ := bind_ok ok
  split at read
  · cases read
  simp only [pure_bind] at read
  obtain ⟨_,hit,eq⟩ := bind_ok read
  cases Except.ok.inj eq
  exact m.bound hit

private theorem Matched.floatNumber (m : Matched d g) :
    Ensures (fun (x,r) => g.floatInteger r x) (floatInteger d n) := by
  unfold Ensures floatInteger
  intro pair ok
  obtain ⟨x,hit,eq⟩ := bind_ok ok
  cases x with
  | lit w =>
    cases Except.ok.inj eq
    refine ⟨.word,rfl,rfl,?_,by simp⟩
    exact IntRep.encode_decode64 false w
  | reg i =>
    simp only [m.ty] at eq
    split at eq <;> try contradiction
    cases Except.ok.inj eq
    exact ⟨_,by assumption,rfl,numeric_bound m hit,rfl⟩

private theorem float_operands (target : Typed g i (.fp p)) (input : g.floatInteger r x) :
    Typing.HasOperands g (.scalar i (.ofInt p r x)) := by
  refine ⟨⟨target.2,input⟩,?_⟩
  have slots : Typing.operands (.scalar i (.ofInt p r x)) =
      ([(IR.Role.write,i)],Typing.Traversal.registers x) := by cases x <;> rfl
  rw [slots]
  refine ⟨by simpa using target.1,?_⟩
  intro j used
  cases x <;> try contradiction
  cases List.mem_singleton.mp used
  obtain ⟨_,_,_,arg⟩ := input
  exact ⟨arg.1,.inl rfl⟩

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
    (floatInteger => apply through m.floatNumber; rintro ⟨x,r⟩ type_)
  all_goals try exact float_operands ⟨hi,ty⟩ type_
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
  simp only [openFloating,Bool.and_eq_true,Bool.or_eq_true,tag,index] at opened
  rcases opened.2 with target | head
  · exact .inl target
  right
  cases inputs with
  | nil => contradiction
  | cons n ns =>
    have pair := mapM_ok_iff.mp read
    cases xs with
    | nil => contradiction
    | cons a rest =>
      have hit : floatInput d fn n = .ok a := (List.cons.inj pair).1
      cases a with
      | lit w => simp [hit,Except.toOption,floatArg,OpenArg.reg?] at head
      | reg j =>
        apply List.any_eq_true.mpr
        exact ⟨j,by simp [OpenArg.reads,OpenArg.reg?,floatArg],by simpa [hit,Except.toOption,floatArg,OpenArg.reg?] using head⟩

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
    · split at read
      · exact numeric_bound m read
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
