-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Linear
import Vive.C.Scalar.Motion.Facts
import Vive.C.Scalar.Ordered.Test

/-! A gate on equality to a literal supplies an equation for the
    tested word. A proved equation justifies a removed conditional
    and excludes its false continuation. -/
namespace Vive.C.Scalar.Motion
open Ordered (readWord jumpIf)

structure Fixed where
  key : Place
  word : UInt64

def Fixed.test (f : Fixed) := Expr.binary .eq (readWord f.key) (literal f.word)
def Fixed.memo (f : Fixed) : Memo := ⟨f.key,literal f.word,.literal _ (literal_fit _)⟩

private def literalEq? : Expr → Option Fixed
  | .binary .eq (.load (.outer key)) (.literal _ v) => some ⟨key,v.toNat.toUInt64⟩
  | _ => none

def Fixed.read (e : Expr) : Option {f : Fixed // f.test = e} := do
  let f ← literalEq? e
  if h : f.test = e then some ⟨f,h⟩ else none

def Fixed.claim (e : Expr) := (Fixed.read e).map (·.val.memo)

def Need.knows (n : Need) (e : Expr) := (Fixed.claim e).any (n.saved.contains ·)

def Need.rejects (n : Need) (b : Block) (after_ : String) :=
  match b with
  | .transfer ⟨[],[.branch t yes],_⟩ => n.knows t && yes != after_
  | _ => false

def Need.assume (n : Need) (xs : List Expr) :=
  {n with saved := n.saved ++ xs.filterMap Fixed.claim}

/-- Restore a test on a direct jump only when its taken branch is
    known. The ordinary control map then checks its destination. -/
def Need.checked (n : Need) (want : Block) (f : Fragment) :=
  match f,want with
  | ⟨[],[],next⟩,.transfer ⟨[],[.branch t _],fallback⟩ => if n.knows t then jumpIf t next fallback else f
  | _,_ => f

end Vive.C.Scalar.Motion
