-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


namespace Vive.C.Objects.Managed
mutual
/-- Structure and initialized contents visible to the caller. Raw
    allocation identities are accounted separately by the snapshot. -/
inductive Contents where
  | word (n : UInt64)
  | product (xs : Members)
  | buffer (capacity : Nat) (xs : Members)
  deriving DecidableEq,Repr
inductive Members where
  | nil
  | cons (head : Contents) (tail : Members)
  deriving DecidableEq,Repr
end

structure Output where
  value : Option Contents
  attempts : Nat
  held : Nat
  deriving DecidableEq,Repr

def Members.ofList : List Contents → Members
  | [] => .nil
  | x::xs => .cons x (ofList xs)

mutual
def Contents.credits : Contents → Nat
  | .word _ => 0
  | .product xs => xs.credits
  | .buffer n xs => n+xs.credits
def Members.credits : Members → Nat
  | .nil => 0
  | .cons x xs => x.credits+xs.credits
end

def Output.credits (o : Output) := o.value.elim 0 Contents.credits

end Vive.C.Objects.Managed
