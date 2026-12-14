-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Floating.Resolution
import ViveProofs.CoreSyntax.StorageOp.Floating.Lexical
import ViveProofs.CoreSyntax.StorageOp.Fixed
import Vive.Core.Result.Lists

/-! A parameter leaves the IEEE precision open. Word operands keep their
    lexical values and floating operands keep their register identities. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core Check

def Parameter (s : OperandScope) (name : String) :=
  ∃ i n, SystemOp.Place s name i ∧ (s.slot i).ty = .var n

def Input (s : OperandScope) (fn : FloatFn) (name : String) (a : Arg) :=
  if fn.takesLiteral then
    if fn == .ofInt then Numeric s name a else SystemOp.Word s name a
  else ∃ i, SystemOp.Place s name i ∧ a = .reg i

def Inputs (s : OperandScope) (fn : FloatFn) : List String → List Arg → Prop
  | [],[] => True
  | name::names,a::xs => Input s fn name a ∧ Inputs s fn names xs
  | _,_ => False

private theorem input_iff : floatInput s fn name = .ok a ↔ Input s fn name a := by
  unfold floatInput Input
  split
  · split <;> first | exact numeric_iff | exact SystemOp.word_iff
  rw [Header.bind_iff]
  simp [SystemOp.Place,pure,Except.pure,eq_comm]

private theorem inputs_iff : args.mapM (floatInput s fn) = .ok xs ↔ Inputs s fn args xs := by
  rw [Result.mapM_ok_iff]
  induction args generalizing xs <;> cases xs <;> simp_all [Inputs,input_iff]

def Generic (s : OperandScope) (key dst : String) (args : List String) :=
  s.decl.params ≠ [] ∧ (Parameter s dst ∨
    ∃ fn n i k, FloatFn.ofName? key = some fn ∧ args.head? = some n ∧
      Input s fn n (.reg i) ∧ (s.slot i).ty = .var k)

private theorem source_iff :
    ((floatInput s fn n).toOption.any fun a => (floatArg a).reg?.any fun i => (s.slot i).ty matches .var _) ↔
      ∃ i, Input s fn n (.reg i) ∧ ∃ k, (s.slot i).ty = .var k := by
  simp only [←input_iff]
  cases h : floatInput s fn n with
  | error _ => simp [Except.toOption,h]
  | ok a =>
    cases a with
    | lit => simp [Except.toOption,h,floatArg,OpenArg.reg?]
    | reg i => cases t : (s.slot i).ty <;> simp [Except.toOption,h,floatArg,OpenArg.reg?,t]

private theorem generic_iff (tag : FloatFn.ofName? key = some fn) (index : s.index dst = .ok i) :
    openFloating s fn i args ↔ Generic s key dst args := by
  have target : ((s.slot i).ty matches .var _) ↔ Parameter s dst := by
    cases h : (s.slot i).ty <;> simp [Parameter,SystemOp.Place,index,h]
  cases args <;> simp [openFloating,Generic,tag] <;>
    intro _ <;> first | exact target | exact or_congr target source_iff

def Open (s : OperandScope) (key dst : String) (args : List String) (op : Op) :=
  ∃ fn, FloatFn.ofName? key = some fn ∧ ∃ i, SystemOp.Place s dst i ∧ ∃ xs, Inputs s fn args xs ∧
    fn.accepts (s.slot i).ty ((xs.map floatArg).map (OpenArg.map fun j => (s.slot j).ty)) ∧
    op = .openScalar i (.floating fn) (xs.map floatArg)

def Accepted (s : OperandScope) (key dst : String) (args : List String) (op : Op) :=
  (¬Generic s key dst args ∧ Meaning s key dst args op) ∨
  (Generic s key dst args ∧ Open s key dst args op)

theorem typed_iff : typedFloating s key dst args = .ok op ↔ Accepted s key dst args op := by
  unfold typedFloating Accepted Open
  cases tag : FloatFn.ofName? key <;> cases index : s.index dst
  all_goals try {
    have absent : ¬ Meaning s key dst args op := mt lookup (by simp [tag,index])
    simp [tag,index,absent,SystemOp.Place,Header.bind_iff] }
  rename_i fn i
  rw [←generic_iff tag index]
  by_cases opened : openFloating s fn i args <;>
    simp only [index,tag,SystemOp.Place,Option.some.injEq,Except.ok.injEq,exists_eq_left',
      Header.bind_iff,opened,Bool.false_eq_true,↓reduceIte,not_true_eq_false,not_false_eq_true,
      false_and,true_and,false_or,or_false,pure_bind,bind_pure]
  case neg => exact resolve_iff tag index
  simp only [inputs_iff]
  refine exists_congr fun xs => and_congr_right fun _ => ?_
  split
  · rename_i allowed
    exact ⟨fun read => ⟨allowed,(Except.ok.inj read).symm⟩,fun h => by rw [h.2]; rfl⟩
  · rename_i denied
    constructor
    · intro bad; cases bad
    · exact fun h => (denied h.1).elim

private def role (fn : FloatFn) := if fn.takesLiteral then Role.word else Role.place

private theorem roles (tag : FloatFn.ofName? key = some fn)
    (arity : n = fn.arity ∨ fn = .fromBits ∧ n = 2) :
    Fixed floatOps key (.place :: List.replicate n (role fn)) := by
  rcases arity with rfl | ⟨rfl,rfl⟩
  all_goals unfold FloatFn.ofName? at tag
  all_goals split at tag <;> cases tag <;> decide

private theorem fits (read : Inputs s fn args xs) (names : NamesOn s args) :
    Fits (List.replicate args.length (role fn)) none args := by
  induction args generalizing xs with
  | nil => rfl
  | cons name args ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨first,rest⟩ := read
      refine ⟨?_,ih rest names.tail⟩
      unfold Input at first
      unfold role
      split at first <;> rename_i word_ <;> simp only [word_,Bool.false_eq_true,↓reduceIte]
      · split at first
        · exact numeric_word (names.get name) first
        · exact (names.get name).word first
      obtain ⟨i,hit,_⟩ := first
      exact (names.get name) i hit

theorem Accepted.lexical_on (names : NamesOn s (key::dst::args)) (h : Accepted s key dst args op) :
    floatOps.accepts (key::dst::args) := by
  rcases h with ⟨_,closed⟩ | ⟨_,fn,tag,i,index,xs,actual,valid,_⟩
  · exact Floating.lexical_on names closed
  have arity : args.length = fn.arity ∨ fn = .fromBits ∧ args.length = 2 := by
    simp only [FloatFn.accepts,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.length_map,
      Result.mapM_length (inputs_iff.mpr actual)] at valid
    exact valid.1.1.1
  exact (roles tag arity).accepts ⟨(names.get dst) i index,fits actual names.tail.tail⟩

end ViveProofs.CoreSyntax.StorageOp.Floating
