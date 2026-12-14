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
  refine ⟨⟨target.2,input⟩,?_,?_⟩
  · intro j used
    cases x <;> cases List.mem_singleton.mp used <;> exact target.1
  · intro j used
    cases x <;> try contradiction
    cases List.mem_singleton.mp used
    obtain ⟨_,_,_,arg⟩ := input
    exact ⟨arg.1,.inl rfl⟩

private theorem branches {p : Prop} [Decidable p] {a b : Result α}
    (yes : Ensures Q a) (no : Ensures Q b) : Ensures Q (if p then a else b) := by
  split <;> assumption

/-- Extraction reads the operand precision. The remaining instructions
    read the target precision before matching their operands. -/
macro "scalarCases" : tactic => `(tactic| (
  unfold resolveScalar
  apply branches
  case' yes => split <;> try exact ensures_throw _
  case' no =>
    split <;> try exact ensures_throw _
    simp only [pure_bind]
    split <;> try exact ensures_throw _
))

private theorem Matched.scalars (m : Matched d g) (hi : i < g.slots.size) :
    Ensures (Typing.HasOperands g) (resolveScalar d fn i name inputs) := by
  scalarCases
  all_goals typedReads m
    (OperandScope.float => apply through m.floating; rintro ⟨_,_⟩ ⟨_,_⟩)
    (floatInteger => apply through m.floatNumber; rintro ⟨x,r⟩ type_)
    (expectTy => apply through (Matched.checksType m); intro _ _)
  all_goals try simp only [m.ty] at *
  all_goals try exact float_operands ⟨hi,by assumption⟩ type_
  all_goals try split
  all_goals operandShape
  all_goals repeat' first | assumption | rfl | constructor
  all_goals simp_all only [Typing.Shape,Typing.Scalar,beq_iff_eq]
  exact Ne.symm (by assumption)

theorem typedFloating_rule
    (closed : ∀ fn i, d.index dst = .ok i → Ensures Q (resolveScalar d fn i name inputs))
    (param : ∀ fn i xs, d.index dst = .ok i → inputs.mapM (floatInput d fn) = .ok xs →
      openFloating d fn i inputs → fn.accepts (d.slot i).ty ((xs.map floatArg).map (OpenArg.map fun j => (d.slot j).ty)) →
      Q (.openScalar i (.floating fn) (xs.map floatArg))) :
    Ensures Q (typedFloating d name dst inputs) := by
  unfold Ensures at closed ⊢
  intro op ok
  unfold typedFloating at ok
  cases tag : FloatFn.ofName? name <;> simp only [tag] at ok
  · contradiction
  rename_i fn
  obtain ⟨i,index,ok⟩ := bind_ok ok
  by_cases opened : openFloating d fn i inputs <;>
    simp only [opened,Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure] at ok
  case neg => exact closed fn i index op ok
  obtain ⟨xs,args,ok⟩ := bind_ok ok
  split at ok
  · cases Except.ok.inj ok
    exact param fn i xs index args opened (by assumption)
  · contradiction

theorem Matched.typedFloats (m : Matched d g) : Ensures (Typing.HasOperands g) (typedFloating d name dst inputs) := by
  apply typedFloating_rule (fun _ _ hit => m.scalars (m.bound hit))
  intro fn i xs index args opened allowed
  refine ⟨?_,?_⟩
  · simp only [m.ty] at allowed
    refine ⟨?_,allowed⟩
    simp only [←m.ty]
    simp only [openFloating,Bool.and_eq_true,Bool.or_eq_true] at opened
    rcases opened.2 with target | head
    · exact .inl target
    right
    rw [mapM_ok_iff] at args
    rcases inputs with _ | ⟨n,ns⟩ <;> rcases xs with _ | ⟨a,rest⟩ <;> try contradiction
    have hit := (List.cons.inj args).1
    cases a <;> simp [hit,Except.toOption,floatArg,OpenArg.reg?] at head
    simp [OpenArg.reads,OpenArg.reg?,floatArg]
    exact .inl head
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
