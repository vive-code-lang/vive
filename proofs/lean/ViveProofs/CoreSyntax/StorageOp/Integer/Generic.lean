-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Resolution

/-! The open instruction records ordered reads and exact literals. The
    domain of each parameter is supplied when the body is specialized. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core Check

inductive OpenInputs (s : OperandScope) (t : Ty) : List String → List Nat → List Int → Prop
  | nil : OpenInputs s t [] [] []
  | literal (value : Number x n) (tail : OpenInputs s t xs ids ns) : OpenInputs s t (x::xs) ids (n::ns)
  | place (name : RegisterText x) (slot : SystemOp.Typed s x t i) (tail : OpenInputs s t xs ids ns) :
      OpenInputs s t (x::xs) (i::ids) ns

theorem OpenInputs.valid (read : OpenInputs s t xs ids ns) (w : String) (hit : w ∈ xs) (names : Named s w) :
    Role.integer.valid w := by
  induction read with
  | nil => contradiction
  | literal n _ rest =>
    rcases List.mem_cons.mp hit with rfl | mem
    · exact n.valid
    exact rest mem
  | place _ typed _ rest =>
    rcases List.mem_cons.mp hit with rfl | mem
    · exact .inl (.inl (names.typed typed))
    exact rest mem

private theorem inputs_iff : openOperands s t xs = .ok (ids,ns) ↔ OpenInputs s t xs ids ns := by
  constructor
  · intro read
    induction xs generalizing ids ns with
    | nil => cases Except.ok.inj read; exact .nil
    | cons x xs ih =>
      simp only [openOperands] at read
      obtain ⟨⟨ys,vs⟩,tail,read⟩ := Result.bind_ok read
      obtain ⟨lit,hit,read⟩ := Result.bind_ok read
      cases lit <;> simp only [pure_bind] at read
      · obtain ⟨i,slot,eq⟩ := Result.bind_ok read
        cases Except.ok.inj eq
        exact .place (register_iff.mp hit) (SystemOp.typed_iff.mp slot) (ih tail)
      cases Except.ok.inj read
      exact .literal (number_iff.mp hit) (ih tail)
  · intro read
    induction read with
    | nil => rfl
    | literal n _ rest => simp only [openOperands,rest,number_iff.mpr n,bind,Except.bind,pure,Except.pure]
    | place name slot _ rest =>
      simp only [openOperands,rest,register_iff.mpr name,SystemOp.typed_iff.mpr slot,bind,Except.bind,pure,Except.pure]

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

def OpenArgs (s : OperandScope) (fn : IntFn) (t : Ty) (xs : List String) (ids : List Nat) (ns : List IntLiteral) :=
  (∃ upper, Endpoint s fn t xs upper ∧ ids = [] ∧ ns = [.endpoint upper]) ∨
    (¬∃ upper, Endpoint s fn t xs upper) ∧ ∃ vals, OpenInputs s t xs ids vals ∧ ns = vals.map .value

theorem OpenArgs.valid (read : OpenArgs s fn t xs ids ns) (w : String) (hit : w ∈ xs) (names : Named s w) :
    Role.integer.valid w := by
  rcases read with ⟨_,ep,_⟩ | ⟨_,_,ordinary,_⟩
  · exact ep.valid hit
  exact ordinary.valid w hit names

private theorem args_iff : openInputs s fn t xs = .ok (ids,ns) ↔ OpenArgs s fn t xs ids ns := by
  simp only [OpenArgs, ←endpoint_iff, ←inputs_iff]
  cases hit : integerEndpoint? s fn t xs with
  | some upper => simp [openInputs,hit,pure,Except.pure,eq_comm]
  | none =>
    cases read : openOperands s t xs with
    | error msg => simp [openInputs,hit,read,bind,Except.bind,pure,Except.pure]
    | ok pair => cases pair; simp [openInputs,hit,read,bind,Except.bind,pure,Except.pure,and_assoc,exists_and_left,eq_comm]

def Open (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  s.decl.params ≠ [] ∧ ∃ i t ids ns, SystemOp.Place s out i ∧ Source s fn (s.slot i).ty args t ∧
    ((∃ n, (s.slot i).ty = .var n) ∨ ∃ n, t = .var n) ∧
    (if fn.compares then (s.slot i).ty = .boolean else (s.slot i).ty.admitsInteger) ∧
    t.admitsInteger ∧ args.length = (if fn.unary then 1 else 2) ∧ OpenArgs s fn t args ids ns ∧
    op = .openScalar i (.integer fn) ids ns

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
    obtain ⟨⟨ids,ns⟩,reads,eq⟩ := Result.bind_ok ok
    exact .inr ⟨by simpa using empty,i,t,ids,ns,index,source_iff.mp origin,open_iff.mp opened,
      target_iff.mp target, source_,eq_of_beq size_,args_iff.mp reads,(Except.ok.inj eq).symm⟩
  · rintro (ground | ⟨params,i,t,ids,ns,index,origin,opened,target,source_,size_,reads,rfl⟩)
    · have ok := resolve_iff.mpr ground
      obtain ⟨i,_,t,_,index,dst,origin,src,_⟩ := ground
      change s.index out = .ok i at index
      simp [typedInteger,index,source_iff.mpr origin,closed dst src,ok,bind,Except.bind,pure,Except.pure]
    change s.index out = .ok i at index
    simp [typedInteger,params,index,source_iff.mpr origin,open_iff.mpr opened,target_iff.mpr target,
      source_,size_,args_iff.mpr reads,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Integer
