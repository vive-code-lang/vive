-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks
import Vive.Core.IR.Program
import Vive.C.Statement

/-! Compare logical positions to the actual operand places in parsed
    C expressions. A byte access currently requires its complete u8
    condition. Calibrated guard elision can extend this rule. -/
namespace Vive.Core.Native.ViewC
open C.Scalar (Expr Place)
open C.Views (Vars word? view?)

def reads (vars : Vars) : Arg → Expr → Prop
  | .lit x,.literal ty n => ty = .u64 ∧ n = (x.toNat : Int)
  | .reg i,.load (.outer p) => word? vars p = some i
  | _,_ => False
instance : Decidable (reads vars arg e) := by unfold reads; split <;> infer_instance

def length (vars : Vars) (i : Nat) : Expr → Prop
  | .load (.outer (.field p "len")) => view? vars p = some i
  | _ => False
instance : Decidable (length vars i e) := by unfold length; split <;> infer_instance

def operator : IR.Bin → Option C.Scalar.Binary
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .band => some .band | .bor => some .bor | .xor => some .xor
  | _ => none

def compare : IR.Cmp → C.Scalar.Binary
  | .eq => .eq | .lt => .lt | .le => .le

def binary (vars : Vars) (f : Option C.Scalar.Binary) (a b : Arg) : Expr → Prop
  | .binary op x y => f = some op ∧ reads vars a x ∧ reads vars b y
  | _ => False
instance : Decidable (binary vars op a b e) := by unfold binary; split <;> infer_instance

def byte (vars : Vars) (guard : Option Expr) (t : C.Views.Transfer) : Op → Prop
  | .byteLoad dst src index .u8 => match t.action with
    | .load p => word? vars p = some dst ∧ view? vars t.view = some src ∧ reads vars index t.index ∧
        guard = some t.toOperands.room
    | _ => False
  | .byteStore dst index val .u8 => match t.action with
    | .store x => view? vars t.view true = some dst ∧ reads vars index t.index ∧ reads vars val x ∧
        guard = some (.andAlso t.toOperands.room (.binary .le x (.literal .int 255)))
    | _ => False
  | _ => False

instance : Decidable (byte vars test t op) := by
  unfold byte
  split <;> first | infer_instance | (cases t.action <;> dsimp only <;> infer_instance)

def assignments (vars : Vars) (dst : Place) (e : Expr) : Op → Prop
  | .set i a => word? vars dst = some i ∧ reads vars a e
  | .bin f i a b => word? vars dst = some i ∧ binary vars (operator f) a b e
  | .len i j => word? vars dst = some i ∧ length vars j e
  | _ => False
instance : Decidable (assignments vars dst e op) := by unfold assignments; split <;> infer_instance

def operation (vars : Vars) (y n : Nat) : Op → C.Views.Block → Prop
  | .drop _,.jump l | .clear _,.jump l => l = C.label y
  | op,.assign dst e l => l = C.label y ∧ assignments vars dst e op
  | .cmp f a b,.branch e yes no => yes = C.label y ∧ no = C.label n ∧ binary vars (some (compare f)) a b e
  | op,.byte guard t => t.success = C.label y ∧ t.failure = some (C.label n) ∧ byte vars guard t op
  | _,_ => False
instance : Decidable (operation vars y n op code) := by unfold operation; split <;> infer_instance

def block (vars : Vars) : Instr → C.Views.Block → Prop
  | .ret flag,.ret ok => flag = ok
  | .jump j,.jump l => l = C.label j
  | .step op y n,b => operation vars y n op b
  | _,_ => False
instance : Decidable (block vars ins code) := by unfold block; split <;> infer_instance

end Vive.Core.Native.ViewC
