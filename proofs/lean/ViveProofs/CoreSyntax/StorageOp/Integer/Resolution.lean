-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Arguments
import ViveProofs.CoreSyntax.StorageOp.Integer.Source

/-! Integer resolution binds the destination domain and source
    representation to the instruction. Bitwise and modular
    operations require an unrestricted destination. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (OperandScope resolveInteger)
open Header (bind_iff)

def emit (fn : IntFn) (i : Nat) (src : IntRep) (dst : IntDomain) (a b : Arg) : Op :=
  .scalar i (.integer ⟨fn,src,dst⟩ a b)

def Integral (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  ∃ i dst t src, SystemOp.Place s out i ∧ ResultDomain fn (s.slot i).ty dst ∧
    Source s fn (s.slot i).ty args t ∧ Domain t src ∧ Enabled fn dst ∧
    Arguments fn s t src args (emit fn i src.rep dst) op

def FromFloat (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  ∃ i dst name p j, fn = .cast ∧ args = [name] ∧ SystemOp.Place s out i ∧
    ResultDomain fn (s.slot i).ty dst ∧ Source s fn (s.slot i).ty args (.fp p) ∧
    SystemOp.Typed s name (.fp p) j ∧ op = .scalar i (.toInt p dst j)

def Meaning (s : OperandScope) (fn : IntFn) (out : String) (args : List String) (op : Op) :=
  Integral s fn out args op ∨ FromFloat s fn out args op

theorem resolve_iff : resolveInteger s fn out args = .ok op ↔ Meaning s fn out args op := by
  constructor
  · intro ok
    obtain ⟨i,index,more⟩ := bind_iff.mp ok
    obtain ⟨dst,target,more⟩ := bind_iff.mp more
    by_cases count : (args.length == (if fn.unary then 1 else 2)) = true
    case neg => simp only [if_neg count] at more; cases more
    simp only [if_pos count,pure_bind] at more
    obtain ⟨t,source,more⟩ := bind_iff.mp more
    cases found : fn.floatSource? t with
    | some p =>
      simp only [found] at more
      obtain ⟨j,read,eq⟩ := bind_iff.mp more
      have pair : fn = .cast ∧ t = .fp p := by
        unfold IntFn.floatSource? at found
        split at found <;> cases found
        exact ⟨rfl,rfl⟩
      obtain ⟨rfl,rfl⟩ := pair
      obtain ⟨name,rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq count)
      exact .inr ⟨i,dst,name,p,j,rfl,rfl,index,result_iff.mp target,source_iff.mp source,
        SystemOp.typed_iff.mp read,(Except.ok.inj eq).symm⟩
    | none =>
      left
      simp only [found] at more
      obtain ⟨src,domain,more⟩ := bind_iff.mp more
      by_cases yes : Enabled fn dst
      case neg => rw [if_neg (mt enabled_iff.mp yes)] at more; cases more
      rw [if_pos (enabled_iff.mpr yes)] at more
      obtain ⟨⟨x,y⟩,inputs,eq⟩ := bind_iff.mp more
      exact ⟨i,dst,t,src,index,result_iff.mp target,source_iff.mp source,domain_iff.mp domain,yes,
        arguments_iff.mp ⟨beq_iff_eq.mp count,(x,y),inputs,Except.ok.inj eq⟩⟩
  · rintro (⟨i,dst,t,src,index,target,source,domain,yes,read⟩ | cast)
    case inr =>
      obtain ⟨i,dst,name,p,j,rfl,rfl,index,target,source,typed,rfl⟩ := cast
      unfold resolveInteger
      change s.index out = .ok i at index
      simp [index,result_iff.mpr target,source_iff.mpr source,IntFn.unary,IntFn.floatSource?,show [name].head! = name from rfl,
        SystemOp.typed_iff.mpr typed,bind,Except.bind,pure,Except.pure]
    obtain ⟨count,⟨x,y⟩,inputs,rfl⟩ := arguments_iff.mpr read
    refine bind_iff.mpr ⟨i,index,bind_iff.mpr ⟨dst,result_iff.mpr target,?_⟩⟩
    simp only [count,beq_self_eq_true,↓reduceIte,pure_bind]
    refine bind_iff.mpr ⟨t,source_iff.mpr source,?_⟩
    have plain : fn.floatSource? t = none := by cases domain <;> cases fn <;> rfl
    simp only [plain]
    refine bind_iff.mpr ⟨src,domain_iff.mpr domain,?_⟩
    rw [if_pos (enabled_iff.mpr yes)]
    exact bind_iff.mpr ⟨(x,y),inputs,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Integer
