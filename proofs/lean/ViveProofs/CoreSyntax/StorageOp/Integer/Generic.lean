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
  refine .inl (.inl (.inr ?_))
  simp [Path,Parts,path,OperandName,valid]
  cases upper <;> unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial <;> dsimp <;> decide

def OpenInputs (s : OperandScope) (t : Ty) : List String → List (OpenArg Nat) → Prop
  | [],[] => True
  | x :: xs,a :: args => OpenInput s t x a ∧ OpenInputs s t xs args
  | _,_ => False

private theorem inputs_iff {xs : List String} : xs.mapM (openOperand s t) = .ok args ↔ OpenInputs s t xs args := by
  rw [Result.mapM_ok_iff]
  induction xs generalizing args <;> cases args <;> simp_all [OpenInputs,open_operand_iff]

def ShiftInputs (s : OperandScope) (t : Ty) (xs : List String) (args : List (OpenArg Nat)) :=
  ∃ x y k a b, xs = [x,y] ∧ CountType s y k ∧ k.admitsInteger ∧ OpenInput s t x a ∧ OpenInput s k y b ∧ [a,b] = args

def OpenArgs (s : OperandScope) (fn : IntFn) (t : Ty) (xs : List String) (args : List (OpenArg Nat)) :=
  (∃ upper, Endpoint s fn t xs upper ∧ args = [.endpoint upper]) ∨
    (¬∃ upper, Endpoint s fn t xs upper) ∧
      if fn.shifts then ShiftInputs s t xs args else OpenInputs s t xs args

theorem OpenArgs.valid (read : OpenArgs s fn t xs args) (w : String) (hit : w ∈ xs) (names : Named s w) :
    Role.integer.valid w := by
  rcases read with ⟨_,ep,_⟩ | ⟨no,ordinary⟩
  · exact ep.valid hit
  clear no
  split at ordinary
  · obtain ⟨_,_,_,_,_,rfl,_,_,left,right,_⟩ := ordinary
    rcases List.mem_cons.mp hit with rfl | h
    · exact left.valid names
    cases List.mem_singleton.mp h
    exact right.valid names
  induction xs generalizing args with
  | nil => contradiction
  | cons x xs ih =>
    cases args <;> try contradiction
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ordinary.1.valid names
    exact ih mem ordinary.2

private theorem args_iff (size : xs.length = (if fn.unary then 1 else 2)) : openInputs s fn t xs = .ok args ↔ OpenArgs s fn t xs args := by
  simp only [OpenArgs, ←endpoint_iff]
  cases hit : integerEndpoint? s fn t xs with
  | some upper => simp [openInputs,hit,pure,Except.pure]; exact eq_comm
  | none =>
    by_cases shift : fn.shifts
    case neg => simp [openInputs,hit,shift,inputs_iff]
    have binary : fn.unary = false := by cases fn <;> first | rfl | contradiction
    simp [binary] at size
    cases xs <;> try contradiction
    rename_i a rest
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj size)
    have shape : ShiftInputs s t [a,b] args ↔ (s.countType b).admitsInteger ∧
        ∃ x, OpenInput s t a x ∧ ∃ y, OpenInput s (s.countType b) b y ∧ [x,y] = args := by
      simp [ShiftInputs,←count_iff,exists_and_left,and_assoc]
    by_cases count : (s.countType b).admitsInteger <;>
      simp [openInputs,hit,shift,shape,count,Header.bind_iff,open_operand_iff,List.head!,pure,Except.pure]

def OpenDistance (s : OperandScope) (fn : IntFn) (xs : List String) :=
  fn.shifts ∧ ∃ y n, xs[1]? = some y ∧ CountType s y (.var n)

private theorem open_distance : openCount s fn xs ↔ OpenDistance s fn xs := by
  simp only [openCount,OpenDistance,Bool.and_eq_true,←count_iff]
  cases xs[1]? <;> simp
  rename_i text
  cases s.countType text <;> simp

def Open (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  s.decl.params ≠ [] ∧ ∃ i t inputs, SystemOp.Place s out i ∧ Source s fn (s.slot i).ty args t ∧
    (((∃ n, (s.slot i).ty = .var n) ∨ ∃ n, t = .var n) ∨ OpenDistance s fn args) ∧
    (if fn.compares then (s.slot i).ty = .boolean else (s.slot i).ty.admitsInteger) ∧
    fn.admitsSource t ∧ args.length = (if fn.unary then 1 else 2) ∧ OpenArgs s fn t args inputs ∧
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

private theorem closedCount (h : Arguments fn s t src args build op) : openCount s fn args = false := by
  by_cases shift : fn.shifts
  case neg => simp [openCount,shift]
  have binary : fn.unary = false := by cases fn <;> first | rfl | contradiction
  simp only [Arguments,binary,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,b,rfl,_,_,_,read,_⟩ := h
  simp only [RightInput,shift,↓reduceIte,←count_iff] at read
  obtain ⟨_,_,rfl,ty,_⟩ := read
  have fixed : (s.countType b matches .var _) = false := by
    generalize s.countType b = k at ty ⊢
    cases ty <;> rfl
  simpa [openCount,shift] using fixed

theorem typed_iff : typedInteger s fn out args = .ok op ↔ Accepted s fn out args op := by
  constructor
  · intro ok
    unfold typedInteger at ok
    obtain ⟨i,index,ok⟩ := Result.bind_ok ok
    by_cases size_ : (args.length == (if fn.unary then 1 else 2)) = true <;>
      simp only [size_,pure_bind,Bool.false_eq_true,↓reduceIte] at ok
    case neg => contradiction
    obtain ⟨t,origin,ok⟩ := Result.bind_ok ok
    by_cases generic : (!s.decl.params.isEmpty && (openIntegerTypes (s.slot i).ty t || openCount s fn args)) = true <;>
      simp only [generic,Bool.false_eq_true,↓reduceIte] at ok
    case neg =>
      left
      obtain ⟨dst,target,ok⟩ := Result.bind_ok ok
      cases found : fn.floatSource? t with
      | some p =>
        simp only [found] at ok
        obtain ⟨j,read,eq⟩ := Result.bind_ok ok
        have pair : fn = .cast ∧ t = .fp p := by
          unfold IntFn.floatSource? at found
          split at found <;> cases found
          exact ⟨rfl,rfl⟩
        obtain ⟨rfl,rfl⟩ := pair
        obtain ⟨name,rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq size_)
        exact .inr ⟨i,dst,name,p,j,rfl,rfl,index,result_iff.mp target,source_iff.mp origin,
          SystemOp.typed_iff.mp read,(Except.ok.inj eq).symm⟩
      | none =>
        left
        simp only [found] at ok
        obtain ⟨src,domain,ok⟩ := Result.bind_ok ok
        by_cases yes : Enabled fn dst
        case neg => rw [if_neg (mt enabled_iff.mp yes)] at ok; cases ok
        rw [if_pos (enabled_iff.mpr yes)] at ok
        obtain ⟨⟨x,y⟩,inputs,eq⟩ := Result.bind_ok ok
        exact ⟨i,dst,t,src,index,result_iff.mp target,source_iff.mp origin,domain_iff.mp domain,yes,
          arguments_iff.mp ⟨eq_of_beq size_,(x,y),inputs,Except.ok.inj eq⟩⟩
    obtain ⟨params,opened⟩ := Bool.and_eq_true_iff.mp generic
    obtain ⟨⟨⟩,target,ok⟩ := Result.bind_ok ok
    by_cases source_ : fn.admitsSource t <;> simp only [source_,Bool.false_eq_true,↓reduceIte] at ok
    case neg => contradiction
    obtain ⟨inputs,reads,eq⟩ := Result.bind_ok ok
    exact .inr ⟨by simpa using params,i,t,inputs,index,source_iff.mp origin,by simpa only [Bool.or_eq_true,open_iff,open_distance] using opened,
      target_iff.mp target, source_,eq_of_beq size_,(args_iff (eq_of_beq size_)).mp reads,(Except.ok.inj eq).symm⟩
  · rintro (ground | ⟨params,i,t,inputs,index,origin,opened,target,source_,size_,reads,rfl⟩)
    · rcases ground with ⟨i,_,t,_,index,dst,origin,src,yes,operands⟩ | cast
      case inr =>
        obtain ⟨i,_,name,p,_,rfl,rfl,index,dst,origin,typed,rfl⟩ := cast
        change s.index out = .ok i at index
        have fixed : openIntegerTypes (s.slot i).ty (.fp p) = false := by
          have dom := dst.2
          generalize (s.slot i).ty = t at dom ⊢
          cases dom <;> rfl
        simp [typedInteger,index,IntFn.unary,source_iff.mpr origin,fixed,openCount,IntFn.shifts,
          result_iff.mpr dst,IntFn.floatSource?,show [name].head! = name from rfl,
          SystemOp.typed_iff.mpr typed,bind,Except.bind,pure,Except.pure]
      obtain ⟨count,⟨x,y⟩,inputs,rfl⟩ := arguments_iff.mpr operands
      have plain : fn.floatSource? t = none := by cases src <;> cases fn <;> rfl
      change s.index out = .ok i at index
      simp [typedInteger,index,count,source_iff.mpr origin,closed dst src,closedCount operands,
        result_iff.mpr dst,plain,domain_iff.mpr src,enabled_iff.mpr yes,inputs,emit,bind,Except.bind,pure,Except.pure]
    change s.index out = .ok i at index
    have variable_ : (openIntegerTypes (s.slot i).ty t || openCount s fn args) = true := by
      simpa only [Bool.or_eq_true,open_iff,open_distance] using opened
    simp [typedInteger,params,index,source_iff.mpr origin,variable_,target_iff.mpr target,
      source_,size_,(args_iff size_).mpr reads,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Integer
