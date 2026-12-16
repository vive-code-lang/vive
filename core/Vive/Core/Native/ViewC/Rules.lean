-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks
import Vive.Core.IR.Program
import Vive.Core.Native.ViewC.Packed
import Vive.Core.Optimize.BitDemand.Plan

/-! Compare logical positions to the actual operand places in parsed
    C expressions. A byte access matches the tests present in its
    condition; omitted tests require separate checked evidence. -/
namespace Vive.Core.Native.ViewC
open C.Scalar (Expr Place)
open C.Views (Vars word? view?)

def reads (vars : Vars) : Arg → Expr → Prop
  | .lit x,.literal ty n => ty = .u64 ∧ n = (x.toNat : Int)
  | .reg i,.load (.outer p) => word? vars p = some i
  | .reg i,.cast ty (.load (.outer p)) => ty = .u64 ∧ C.Views.number? vars p = some i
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

def operator? : (op : C.Scalar.Binary) → Option {x // operator x = some op}
  | .add => some ⟨.add,rfl⟩
  | .sub => some ⟨.sub,rfl⟩
  | .mul => some ⟨.mul,rfl⟩
  | .band => some ⟨.band,rfl⟩
  | .bor => some ⟨.bor,rfl⟩
  | .xor => some ⟨.xor,rfl⟩
  | _ => none

def shifted : Bin → Option C.Scalar.Binary
  | .shl => some .shl
  | .shr => some .shr
  | _ => none

def shift? : (op : C.Scalar.Binary) → Option {x // shifted x = some op}
  | .shl => some ⟨.shl,rfl⟩
  | .shr => some ⟨.shr,rfl⟩
  | _ => none

def compare : IR.Cmp → C.Scalar.Binary
  | .eq => .eq | .lt => .lt | .le => .le

def binary (vars : Vars) (f : Option C.Scalar.Binary) (a b : Arg) : Expr → Prop
  | .binary op x y => f = some op ∧ reads vars a x ∧ reads vars b y
  | _ => False
instance : Decidable (binary vars op a b e) := by unfold binary; split <;> infer_instance

def readTest (bounds : Bool) (room : Expr) : Option Expr :=
  if bounds then some room else none

def writeTest (bounds size : Bool) (room value : Expr) : Option Expr :=
  let fits := Expr.binary .le value (.literal .int 255)
  match bounds,size with
  | true,true => some (.andAlso room fits)
  | true,false => some room
  | false,true => some fits
  | false,false => none

def byteWith (bounds size : Bool) (vars : Vars) (guard : Option Expr) (t : C.Views.Transfer) : Op → Prop
  | .byteLoad dst src index .u8 => match t.action with
    | .load p => C.Views.number? vars p = some dst ∧ view? vars t.view = some src ∧ reads vars index t.index ∧
        guard = readTest bounds t.toOperands.room
    | _ => False
  | .byteStore dst index val .u8 => match t.action with
    | .store x => view? vars t.view true = some dst ∧ reads vars index t.index ∧ reads vars val x ∧
        guard = writeTest bounds size t.toOperands.room x
    | _ => False
  | _ => False

instance : Decidable (byteWith bounds size vars test t op) := by
  unfold byteWith
  split <;> first | infer_instance | (cases t.action <;> dsimp only <;> infer_instance)

abbrev byte := byteWith true true

def destination (projected : Bool) (vars : C.Views.Vars) (t : C.Views.Packed) (dst : Nat) :=
  match t.action with
  | .load p => C.Views.number? vars p = some dst ∧ (projected = false → C.Views.word32 vars dst → 8*t.layout.bytes+t.shift ≤ 32)
  | _ => False

instance : Decidable (destination projected vars t dst) := by unfold destination; split <;> infer_instance

abbrev readField (projected bounds : Bool) (vars : Vars) (t : C.Views.Packed) (dst src : Nat) (index : Arg) (l : ByteLayout) (no : Nat) :=
  destination projected vars t dst ∧ view? vars t.view = some src ∧ reads vars index t.index ∧
    t.refusal = Packed.branch (Packed.room bounds t.view index l) no

abbrev selectedField (f : BitDemand.Footprint) (bounds : Bool) (vars : Vars)
    (dst src : Nat) (index : Arg) (l : ByteLayout) (y n : Nat) (t : C.Views.Packed) (projected := false) :=
  t.success = C.label y ∧ t.displacement = f.offset ∧ t.shift = f.shift ∧ t.layout = f.layout ∧
    readField projected bounds vars t dst src index l n

def field (projected bounds size : Bool) (vars : Vars) (t : C.Views.Packed) (no : Nat) : Op → Prop
  | .byteLoad dst src index l => t.layout = l ∧ readField projected bounds vars t dst src index l no
  | .byteStore dst index val l => match t.action with
    | .store x => view? vars t.view true = some dst ∧ reads vars index t.index ∧ reads vars val x ∧ t.layout = l ∧
        t.refusal = Packed.branch (Packed.either (Packed.room bounds t.view index l) (Packed.large size l)) no
    | _ => False
  | _ => False

instance : Decidable (field projected bounds size vars t no op) := by
  unfold field
  split <;> first | infer_instance | (cases t.action <;> dsimp only <;> infer_instance)

abbrev packedWith (bounds size : Bool) (vars : Vars) (y n : Nat) (t : C.Views.Packed) (op : Op) (projected := false) :=
  t.success = C.label y ∧ t.displacement = 0 ∧ t.shift = 0 ∧ field projected bounds size vars t n op

namespace Integer

def operand (vars : Vars) (r : IntRep) : Arg → Expr → Prop
  | .reg i,.load (.outer p) =>
    C.Views.number? vars p = some i ∨ C.Views.fixed? vars p = some i ∧ C.Views.repAt vars i = r
  | a,e => reads vars a e

instance : Decidable (operand vars r a e) := by unfold operand; split <;> infer_instance

end Integer

def intCompare : IntFn → Option IR.Cmp
  | .eq => some .eq | .lt => some .lt | .le => some .le | _ => none

/-- A comparison casts both operands to the source representation.
    Reading a Boolean as a word requires explicit widening. -/
def boolean (vars : Vars) (target : Place) (i : Nat) : ScalarInstr → Expr → Prop
  | .boolSet b,.literal ty v =>
    C.Views.flag? vars target = some i ∧ ty = .int ∧ v = (if b then 1 else 0)
  | .wordOfBool j,.cast ty (.load (.outer p)) =>
    word? vars target = some i ∧ ty = .u64 ∧ C.Views.flag? vars p = some j
  | .integer op a b,.binary f (.cast t x) (.cast u y) =>
    C.Views.flag? vars target = some i ∧ op.dst = .word ∧ (intCompare op.fn).map compare = some f ∧
    t = .fixed op.src ∧ u = .fixed op.src ∧ Integer.operand vars op.src a x ∧ Integer.operand vars op.src b y
  | _,_ => False
instance : Decidable (boolean vars dst i op e) := by unfold boolean; split <;> infer_instance

def assignments (vars : Vars) (dst : Place) (e : Expr) : Op → Prop
  | .set i a => word? vars dst = some i ∧ reads vars a e
  | .bin f i a b => word? vars dst = some i ∧ binary vars (operator f) a b e
  | .len i j => word? vars dst = some i ∧ length vars j e
  | .scalar i op => boolean vars dst i op e
  | _ => False
instance : Decidable (assignments vars dst e op) := by unfold assignments; split <;> infer_instance

def operation (vars : Vars) (y n : Nat) (op : Op) : C.Views.Block → Prop
  | .jump l => match op with
    | .drop _ | .clear _ => l = C.label y
    | _ => False
  | .assign dst e l => l = C.label y ∧ assignments vars dst e op
  | .branch e yes no => match op with
    | .cmp f a b => yes = C.label y ∧ no = C.label n ∧ binary vars (some (compare f)) a b e
    | _ => False
  | .byte guard t => t.success = C.label y ∧ t.failure = some (C.label n) ∧ byte vars guard t op
  | .packed t => packedWith true true vars y n t op
  | .equal dst left right l => match op with
    | .equalViews i a b => l = C.label y ∧ word? vars dst = some i ∧ view? vars left = some a ∧ view? vars right = some b
    | _ => False
  | _ => False
instance : Decidable (operation vars y n op code) := by
  unfold operation; split <;> first | infer_instance | split <;> infer_instance

def block (vars : Vars) : Instr → C.Views.Block → Prop
  | .ret flag,.ret ok => flag = ok
  | .jump j,.jump l => l = C.label j
  | .step op y n,b => operation vars y n op b
  | _,_ => False
instance : Decidable (block vars ins code) := by unfold block; split <;> infer_instance

end Vive.Core.Native.ViewC
