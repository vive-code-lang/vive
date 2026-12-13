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

def Generic (s : OperandScope) (key dst : String) (args : List String) :=
  s.decl.params ≠ [] ∧ (Parameter s dst ∨
    ((key = "fp.bits" ∨ key = "fp.convert") ∧ ∃ n ∈ args.head?, Parameter s n))

private theorem parameter_iff :
    ((s.index name).toOption.any fun i => (s.slot i).ty matches .var _) ↔ Parameter s name := by
  unfold Parameter SystemOp.Place
  cases h : s.index name with
  | error e => simp [Except.toOption,h]
  | ok i => cases t : (s.slot i).ty <;> simp [Except.toOption,h,t]

private theorem generic_iff : openFloating s key dst args ↔ Generic s key dst args := by
  let parameter := fun n => (s.index n).toOption.any fun i => (s.slot i).ty matches .var _
  have read (n) : parameter n ↔ Parameter s n := parameter_iff
  change (!s.decl.params.isEmpty && (parameter dst ||
    ((key == "fp.bits" || key == "fp.convert") && args.head?.any parameter))) ↔ _
  cases args <;> simp [Generic,read]

def Input (s : OperandScope) (fn : FloatFn) (name : String) (a : Arg) :=
  if fn.wordInput then SystemOp.Word s name a else ∃ i, SystemOp.Place s name i ∧ a = .reg i

def Inputs (s : OperandScope) (fn : FloatFn) : List String → List Arg → Prop
  | [],[] => True
  | name::names,a::xs => Input s fn name a ∧ Inputs s fn names xs
  | _,_ => False

private theorem input_iff : floatInput s fn name = .ok a ↔ Input s fn name a := by
  unfold floatInput Input
  split
  · exact SystemOp.word_iff
  rw [Header.bind_iff]
  simp [SystemOp.Place,pure,Except.pure,eq_comm]

private theorem inputs_iff : args.mapM (floatInput s fn) = .ok xs ↔ Inputs s fn args xs := by
  rw [Result.mapM_ok_iff]
  induction args generalizing xs <;> cases xs <;> simp_all [Inputs,input_iff]

def Open (s : OperandScope) (key dst : String) (args : List String) (op : Op) :=
  ∃ fn, FloatFn.ofName? key = some fn ∧ ∃ i, SystemOp.Place s dst i ∧ ∃ xs, Inputs s fn args xs ∧
    fn.accepts (s.slot i).ty ((floatReads xs).map fun j => (s.slot j).ty) (floatLiterals xs) ∧
    op = .openScalar i (.floating fn) (floatReads xs) (floatLiterals xs)

def Accepted (s : OperandScope) (key dst : String) (args : List String) (op : Op) :=
  (¬Generic s key dst args ∧ Meaning s key dst args op) ∨
  (Generic s key dst args ∧ Open s key dst args op)

theorem typed_iff : typedFloating s key dst args = .ok op ↔ Accepted s key dst args op := by
  unfold Accepted
  rw [←generic_iff]
  by_cases open_ : openFloating s key dst args <;>
    simp only [typedFloating,open_,Bool.false_eq_true,↓reduceIte,not_true_eq_false,not_false_eq_true,
      false_and,true_and,false_or,or_false,bind_pure,pure_bind]
  case neg => exact resolve_iff
  unfold Open
  cases tag : FloatFn.ofName? key with
  | none => simp [tag]
  | some fn =>
    simp only [tag,Option.some.injEq,exists_eq_left',Header.bind_iff,inputs_iff,SystemOp.Place]
    refine exists_congr fun i => and_congr_right fun _ => exists_congr fun xs => and_congr_right fun _ => ?_
    split
    · rename_i allowed
      exact ⟨fun read => ⟨allowed,(Except.ok.inj read).symm⟩,fun h => by rw [h.2]; rfl⟩
    · rename_i denied
      constructor
      · intro bad; cases bad
      · exact fun h => (denied h.1).elim

private theorem size (xs : List Arg) : (floatReads xs).length + (floatLiterals xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [floatReads,floatLiterals,List.filterMap_cons,List.length_cons] at * <;> omega

private def role (fn : FloatFn) := if fn.wordInput then Role.word else Role.place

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
      · exact (names.get name).word first
      obtain ⟨i,hit,_⟩ := first
      exact (names.get name) i hit

theorem Accepted.lexical_on (names : NamesOn s (key::dst::args)) (h : Accepted s key dst args op) :
    floatOps.accepts (key::dst::args) := by
  rcases h with ⟨_,closed⟩ | ⟨_,fn,tag,i,index,xs,actual,valid,_⟩
  · exact Floating.lexical_on names closed
  have arity : args.length = fn.arity ∨ fn = .fromBits ∧ args.length = 2 := by
    simp only [FloatFn.accepts,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.length_map,
      size,Result.mapM_length (inputs_iff.mpr actual)] at valid
    exact valid.1.1.1
  exact (roles tag arity).accepts ⟨(names.get dst) i index,fits actual names.tail.tail⟩

end ViveProofs.CoreSyntax.StorageOp.Floating
