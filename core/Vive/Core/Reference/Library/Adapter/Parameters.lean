-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! Public scalar-result calls on a collection retain up to two word
    arguments, followed by a result tag and scalar payload. -/
namespace Vive.Core.Reference.Library.Adapter

inductive Arity where | zero | one | two
  deriving DecidableEq

def Arity.size : Arity → Nat | .zero => 0 | .one => 1 | .two => 2

def Arity.frame (v a b tag out : α) : Arity → Array α
  | .zero => #[v,tag,out]
  | .one => #[v,a,tag,out]
  | .two => #[v,a,b,tag,out]

def formals (receiver : Ty) (arity : Nat) :=
  [(receiver,true)] ++ List.replicate arity (.word,true) ++ [(.word,false),(.word,false)]

end Vive.Core.Reference.Library.Adapter
