-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Arguments
import ViveProofs.CoreSyntax.StorageOp.Integer.Source

/-! Integer resolution binds the destination domain and source
    representation to the instruction. Bitwise and modular
    operations require an unrestricted destination. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (OperandScope)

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

end ViveProofs.CoreSyntax.StorageOp.Integer
