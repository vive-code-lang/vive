-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Scope
import Vive.Core.Native.ScalarC.Layout

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Block ctype)
open C.Objects (Storage)
open C.Scalar (Expr)
open ScalarC.Workers (ValidDomain)

def Normal (t : Storage) (bits : UInt64) := intWord ((ctype t).convert bits.toNat) = bits
instance : Decidable (Normal t bits) := by unfold Normal; infer_instance

def Scope.integer (ctx : Scope) (r : IntRep) : Arg → Prop
  | .lit w => Normal (.integer r) w
  | .reg i => ctx.cell (.integer r) i

instance : Decidable (Scope.integer ctx r x) := by unfold Scope.integer; split <;> infer_instance

def mutable (ctx : Scope) (i : Nat) := (ctx.vars[i]?).any (!·.constant)

def Scope.rightStorage (ctx : Scope) (op : IntOp) (y : Arg) :=
  if op.fn.shifts then
    match y with
    | .reg i => match ctx.kind i with
      | .number (.integer r) => r
      | _ => op.src
    | .lit _ => IntDomain.word.rep
  else op.src

abbrev IntTypes (s : Scope) (op : IntOp) (x y : Arg) (i : Nat) (k : Storage) :=
  ValidDomain op.dst ∧ s.integer op.src x ∧ s.integer (s.rightStorage op y) y ∧ s.cell k i ∧ mutable s i

def physicalType (op : IntOp) := if op.fn.compares then Storage.flag else .integer op.dst.rep

abbrev ZeroDivisor (op : IntOp) (y : Arg) := y = .lit 0 ∧ (op.fn matches .div | .rem)

inductive Integral (s : Scope) (op : IntOp) (x y : Arg) (dst : Nat) (yes no : String) : Block → Prop where
  | zero (bad : ZeroDivisor op y) : Integral s op x y dst yes no (.jump no)
  | checked (types : IntTypes s op x y dst (.integer op.dst.rep))
      (same : op.fn == .cast ∨ op.src = op.dst.rep)
      (cert : ScalarC.Certificate s.homes op x y dst yes no (some f)) : Integral s op x y dst yes no (.fragment f)
  | plain (types : IntTypes s op x y dst (physicalType op)) (common : ScalarC.Plain.Compatible op)
      (operands : s.homes.operands x y dst = some args) (expr : ScalarC.Plain.expression? op args.left args.right = some rhs) :
      Integral s op x y dst yes no (.assign args.dst rhs yes)

def integral (s : Scope) (op : IntOp) (x y : Arg) (dst : Nat) (yes no : String) :
    (b : Block) → Option (PLift (Integral s op x y dst yes no b))
  | .jump label =>
    if h : ZeroDivisor op y ∧ no = label then some ⟨by rw [←h.2]; exact .zero h.1⟩ else none
  | .fragment f => do
    if ok : IntTypes s op x y dst (.integer op.dst.rep) ∧ (op.fn == .cast ∨ op.src = op.dst.rep) then
      return ⟨.checked ok.1 ok.2 (← ScalarC.certify? s.homes op x y dst yes no (some f))⟩
    else none
  | .assign d v l =>
    if ok : IntTypes s op x y dst (physicalType op) ∧ ScalarC.Plain.Compatible op then
      match h : s.homes.operands x y dst with
      | none => none
      | some args =>
        if correct : args.dst = d ∧ ScalarC.Plain.expression? op args.left args.right = some v ∧ yes = l then
          some ⟨by rw [←correct.1,←correct.2.2]; exact .plain ok.1 ok.2 h correct.2.1⟩
        else none
    else none
  | _ => none

end Vive.Core.Native.ObjectC.Machine
