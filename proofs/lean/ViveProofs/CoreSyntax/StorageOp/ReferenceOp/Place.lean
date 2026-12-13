-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Measure
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Access

/-! Borrowing a selected field retains its full place path.
    Reading it requires a duplicable value and a destination
    of the selected type. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Vive.Compiler.Correspondence.Framed

def Borrow (rs : List Record) (s : OperandScope) (dst src : String) (keys : List String) (op : Op) :=
  let route := s.projection src keys
  ∃ i path ty j, SystemOp.Place s route.1 i ∧ Fields.Route rs s.decl.layoutSite (s.slot i).ty route.2 path ty ∧
    SystemOp.Place s dst j ∧ Local s j ∧
    if route.2.isEmpty && (s.slot i).ty.sharesOctets (s.slot j).ty then Operation.host (.shareBytes j i) = op
    else if route.2.isEmpty && ((s.slot i).ty.isView || (s.slot i).ty.isLoanDescriptor || ((s.slot j).ty matches .slice _)) then
      (s.slot j).ty.acceptsWholeLoan (s.slot i).ty ∧ Operation.object (.reborrow j i) = op
    else (s.slot j).ty = .ref ty ∧ Operation.borrow j i path = op

def Copy (rs : List Record) (s : OperandScope) (out : String) (i : Nat) (keys : List String) (op : Op) :=
  ∃ path ty, Fields.Route rs s.decl.layoutSite (s.slot i).ty keys path ty ∧ Admits rs .duplicate ty ∧
    Args.one (fun j => Op.readPlace j i ty path) (Typed s out ty) op

def Query (s : OperandScope) (out : String) (i : Nat) (keys : List String) (op : Op) :=
  ∃ k use, keys = [k] ∧ Measure (s.slot i).ty k use ∧ Args.one (use · i) (Typed s out .word) op

def ViewStride (rs : List Record) (ty : Ty) (size : Nat) : Prop := match ty with
  | .view _ elem => ∃ obj, ObjectShape.ofType rs elem = .ok obj ∧ obj.layout.size = size
  | .bytes | .mutbytes => size = 1
  | .packedBytes _ fmt => size = fmt.layout.bytes
  | _ => False

def Stride (rs : List Record) (s : OperandScope) (out : String) (i : Nat) (keys : List String) (op : Op) :=
  keys = ["stride"] ∧ ∃ size, ViewStride rs (s.slot i).ty size ∧ size < UInt64.size ∧
    Args.one (fun j => .set j (.lit size.toUInt64)) (Typed s out .word) op

def Discriminant (rs : List Record) (s : OperandScope) (out : String) (i : Nat) (keys : List String) (op : Op) :=
  keys = ["tag"] ∧ ∃ b, (s.slot i).ty.tagAccess? (findDecl? rs Record.name) s.decl.origin = some b ∧
    Args.one (fun j => .scalar j (.tag i b)) (Typed s out .word) op

def Read (rs : List Record) (s : OperandScope) (dst src : String) (keys : List String) (op : Op) :=
  let route := s.projection src keys
  ∃ i, SystemOp.Place s route.1 i ∧ (Query s dst i route.2 op ∨ Stride rs s dst i route.2 op ∨
    Discriminant rs s dst i route.2 op ∨ Copy rs s dst i route.2 op)

def Field (rs : List Record) (s : OperandScope) (dst src key : String) (op : Op) :=
  ∃ i base n ty, Typed s src (.ref base) i ∧ FieldLoan.Declared rs s.decl.layoutSite base key n ty ∧
    Args.one (fun j => Operation.borrow j i ⟨true,[n]⟩) (Ref s dst ty) op

def Cell (s : OperandScope) (dst src : String) (index : Arg) (op : Op) :=
  ∃ i t, SystemOp.Place s src i ∧ (s.slot i).ty.referent = Ty.cell t ∧
    Args.one (fun j => Op.borrowCell j i index) (Ref s dst t) op

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
