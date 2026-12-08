-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Storage
import ViveProofs.CoreSyntax.StorageOp.WordOp.Code

/-! Word operations use a declared destination and literal or
    indexed inputs. A plain comparison controls the successor
    directly, while a select has an explicit destination. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed CompareCode)

inductive Computation (s : OperandScope) : List String → Op → Prop where
  | binary (code : Binary key fn) (dst : Typed s out .word i)
      (x : SystemOp.Word s a v) (y : SystemOp.Word s b w) :
      Computation s [key,out,a,b] (.bin fn i v w)
  | compare (code : CompareCode key cmp) (x : SystemOp.Word s a v) (y : SystemOp.Word s b w) :
      Computation s [key,a,b] (.cmp cmp v w)
  | nonzero (dst : Typed s out .word i) (x : SystemOp.Word s test v)
      (left : SystemOp.Word s yes t) (right : SystemOp.Word s no f) :
      Computation s ["select.nz",out,test,yes,no] (.select .eq i v (.lit 0) f t)
  | select (code : Select key cmp) (dst : Typed s out .word i)
      (x : SystemOp.Word s a v) (y : SystemOp.Word s b w)
      (left : SystemOp.Word s yes t) (right : SystemOp.Word s no f) :
      Computation s [key,out,a,b,yes,no] (.select cmp i v w t f)

theorem Computation.lexical_on (names : NamesOn s ws) (cmd : Computation s ws op) : wordOps.accepts ws := by
  cases cmd with
  | binary k dst x y => exact k.roles.accepts ⟨(names.get _).typed dst,(names.get _).word x,(names.get _).word y,rfl⟩
  | compare k x y => exact (compare_roles k).accepts ⟨(names.get _).word x,(names.get _).word y,rfl⟩
  | nonzero dst x y z =>
    have roles : Fixed wordOps "select.nz" [.place,.word,.word,.word] := by decide
    exact roles.accepts ⟨(names.get _).typed dst,(names.get _).word x,(names.get _).word y,(names.get _).word z,rfl⟩
  | select k dst x y u v =>
    exact k.roles.accepts ⟨(names.get _).typed dst,(names.get _).word x,(names.get _).word y,(names.get _).word u,(names.get _).word v,rfl⟩

theorem Computation.lexical (names : Names s) (cmd : Computation s ws op) : wordOps.accepts ws :=
  Computation.lexical_on (names.on _) cmd

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  Computation s ws op ∨ Storage.Meaning rs s ws op

theorem lexical_on (names : NamesOn s ws) (fields : FieldsNamed rs) (read : Meaning rs s ws op) : Form ws :=
  read.elim (fun v => ⟨wordOps,.head _,v.lexical_on names⟩) (Storage.lexical_on names fields)

theorem lexical (names : Names s) (fields : FieldsNamed rs) (read : Meaning rs s ws op) : Form ws :=
  lexical_on (names.on _) fields read

end ViveProofs.CoreSyntax.StorageOp.WordOp
