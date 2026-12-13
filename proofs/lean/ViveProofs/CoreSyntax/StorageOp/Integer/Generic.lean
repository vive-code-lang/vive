-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Resolution
import Vive.Core.Result.Lists

/-! The open instruction records ordered reads and exact literals. The
    domain of each parameter is supplied when the body is specialized. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core Check

inductive OpenInput (s : OperandScope) (t : Ty) (x : String) : OpenArg Nat → Prop
  | literal (value : Number x n) : OpenInput s t x (.value n)
  | place (name : RegisterText x) (slot : SystemOp.Typed s x t i) : OpenInput s t x (.reg i)

theorem OpenInput.valid (read : OpenInput s t w a) (names : Named s w) : Role.integer.valid w := by
  cases read with
  | literal n => exact n.valid
  | place _ typed => exact .inl (.inl (names.typed typed))

private theorem open_operand_iff : openOperand s t x = .ok a ↔ OpenInput s t x a := by
  constructor
  · intro read
    unfold openOperand at read
    obtain ⟨lit,hit,read⟩ := Result.bind_ok read
    cases lit <;> simp only [pure_bind] at read
    · obtain ⟨i,slot,eq⟩ := Result.bind_ok read
      cases Except.ok.inj eq
      exact .place (register_iff.mp hit) (SystemOp.typed_iff.mp slot)
    cases Except.ok.inj read
    exact .literal (number_iff.mp hit)
  · intro read
    cases read with
    | literal n => simp only [openOperand,number_iff.mpr n,bind,Except.bind,pure,Except.pure]
    | place name slot =>
      simp only [openOperand,register_iff.mpr name,SystemOp.typed_iff.mpr slot,bind,Except.bind,pure,Except.pure]

def Endpoint (s : OperandScope) (fn : IntFn) (t : Ty) (xs : List String) (upper : Bool) : Prop :=
  fn = .set ∧ ∃ name x, t = .var name ∧ xs = [x] ∧
    x.splitOn "." = [name, if upper then "max" else "min"] ∧ Header.Name name ∧ s.integerRegister? x = none

private theorem endpoint_iff : integerEndpoint? s fn t xs = some upper ↔ Endpoint s fn t xs upper := by
  constructor
  · unfold integerEndpoint?
    split <;> try solve | simp
    rename_i param x
    split <;> try solve | simp
    rename_i free
    obtain ⟨valid,missing⟩ := Bool.and_eq_true_iff.mp free
    intro h
    dsimp only at h
    split at h
    · cases h
      exact ⟨rfl,param,x,rfl,rfl,eq_of_beq (by assumption),(Grammar.Lexical.name_iff _ _).mp valid,Option.isNone_iff_eq_none.mp missing⟩
    split at h <;> cases h
    exact ⟨rfl,param,x,rfl,rfl,eq_of_beq (by assumption),(Grammar.Lexical.name_iff _ _).mp valid,Option.isNone_iff_eq_none.mp missing⟩
  · rintro ⟨rfl,name,x,rfl,rfl,path,valid,miss⟩
    cases upper <;> simp [integerEndpoint?,path,miss,(Grammar.Lexical.name_iff _ _).mpr valid]

private theorem Endpoint.valid (h : Endpoint s fn t xs upper) (hit : x ∈ xs) : Role.integer.valid x := by
  obtain ⟨_,name,arg,_,rfl,path,valid,_⟩ := h
  cases List.mem_singleton.mp hit
  refine .inl (.inl (.inr (member_iff.mpr ⟨_,_,path,valid,?_⟩).1))
  cases upper <;> unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial <;> dsimp <;> decide

def OpenInputs (s : OperandScope) (t : Ty) : List String → List (OpenArg Nat) → Prop
  | [],[] => True
  | x :: xs,a :: args => OpenInput s t x a ∧ OpenInputs s t xs args
  | _,_ => False

private theorem inputs_iff {xs : List String} : xs.mapM (openOperand s t) = .ok args ↔ OpenInputs s t xs args := by
  rw [Result.mapM_ok_iff]
  induction xs generalizing args <;> cases args <;> simp_all [OpenInputs,open_operand_iff]

def OpenArgs (s : OperandScope) (fn : IntFn) (t : Ty) (xs : List String) (args : List (OpenArg Nat)) :=
  (∃ upper, Endpoint s fn t xs upper ∧ args = [.endpoint upper]) ∨
    (¬∃ upper, Endpoint s fn t xs upper) ∧ OpenInputs s t xs args

theorem OpenArgs.valid (read : OpenArgs s fn t xs args) (w : String) (hit : w ∈ xs) (names : Named s w) :
    Role.integer.valid w := by
  rcases read with ⟨_,ep,_⟩ | ⟨no,ordinary⟩
  · exact ep.valid hit
  clear no
  induction xs generalizing args with
  | nil => contradiction
  | cons x xs ih =>
    cases args <;> try contradiction
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ordinary.1.valid names
    exact ih mem ordinary.2

private theorem args_iff : openInputs s fn t xs = .ok args ↔ OpenArgs s fn t xs args := by
  simp only [OpenArgs, ←endpoint_iff]
  cases hit : integerEndpoint? s fn t xs with
  | some upper => simp [openInputs,hit,pure,Except.pure,eq_comm]
  | none => simp [openInputs,hit,inputs_iff]

def Open (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  s.decl.params ≠ [] ∧ ∃ i t inputs, SystemOp.Place s out i ∧ Source s fn (s.slot i).ty args t ∧
    ((∃ n, (s.slot i).ty = .var n) ∨ ∃ n, t = .var n) ∧
    (if fn.compares then (s.slot i).ty = .boolean else (s.slot i).ty.admitsInteger) ∧
    t.admitsInteger ∧ args.length = (if fn.unary then 1 else 2) ∧ OpenArgs s fn t args inputs ∧
    op = .openScalar i (.integer fn) inputs

def Accepted (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  Meaning s fn out args op ∨ Open s fn out args op

private theorem open_iff : openIntegerTypes t src ↔ (∃ n, t = .var n) ∨ ∃ n, src = .var n := by
  have var (ty : Ty) : (ty matches .var _) ↔ ∃ n, ty = .var n := by cases ty <;> simp
  unfold openIntegerTypes
  rw [Bool.or_eq_true]
  exact or_congr (var t) (var src)

private theorem target_iff : openIntegerTarget fn dst = .ok () ↔
    (if fn.compares then dst.ty = .boolean else dst.ty.admitsInteger) := by
  unfold openIntegerTarget
  split
  · exact SystemOp.expected
  split <;> simp_all [pure,Except.pure]

private theorem closed (target : ResultDomain fn t d) (source : Domain u s) : openIntegerTypes t u = false := by
  unfold ResultDomain at target
  split at target
  · rw [target.1]; cases source <;> rfl
  cases target.2 <;> cases source <;> rfl

theorem typed_iff : typedInteger s fn out args = .ok op ↔ Accepted s fn out args op := by
  constructor
  · intro ok
    by_cases empty : s.decl.params.isEmpty <;> simp only [typedInteger,empty,↓reduceIte,pure_bind,bind_pure] at ok
    · exact .inl (resolve_iff.mp ok)
    obtain ⟨i,index,ok⟩ := Result.bind_ok ok
    obtain ⟨t,origin,ok⟩ := Result.bind_ok ok
    by_cases opened : openIntegerTypes (s.slot i).ty t <;> simp only [opened,Bool.false_eq_true,↓reduceIte] at ok
    case neg => exact .inl (resolve_iff.mp ok)
    obtain ⟨⟨⟩,target,ok⟩ := Result.bind_ok ok
    by_cases source_ : t.admitsInteger <;> simp only [source_,Bool.false_eq_true,↓reduceIte] at ok
    case neg => contradiction
    by_cases size_ : (args.length == (if fn.unary then 1 else 2)) = true <;>
      simp only [size_,Bool.false_eq_true,↓reduceIte] at ok
    case neg => contradiction
    obtain ⟨inputs,reads,eq⟩ := Result.bind_ok ok
    exact .inr ⟨by simpa using empty,i,t,inputs,index,source_iff.mp origin,open_iff.mp opened,
      target_iff.mp target, source_,eq_of_beq size_,args_iff.mp reads,(Except.ok.inj eq).symm⟩
  · rintro (ground | ⟨params,i,t,inputs,index,origin,opened,target,source_,size_,reads,rfl⟩)
    · have ok := resolve_iff.mpr ground
      obtain ⟨i,_,t,_,index,dst,origin,src,_⟩ := ground
      change s.index out = .ok i at index
      simp [typedInteger,index,source_iff.mpr origin,closed dst src,ok,bind,Except.bind,pure,Except.pure]
    change s.index out = .ok i at index
    simp [typedInteger,params,index,source_iff.mpr origin,open_iff.mpr opened,target_iff.mpr target,
      source_,size_,args_iff.mpr reads,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Integer
