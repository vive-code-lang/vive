-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.HostView

/-- An immutable host region lasts for the call. Records are described by
    named accessors, so a Rust provider can keep its own physical layout. -/
inductive Element where
  | text | record (name : String)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Kind where
  | text | record (name : String) | slice (element : Element)
  deriving BEq, DecidableEq, Repr, Inhabited

def Element.type : Element → Kind
  | .text => .text
  | .record n => .record n

def Kind.spelling : Kind → String
  | .text => "str" | .record n => n
  | .slice .text => "slice.str" | .slice (.record n) => "slice." ++ n

inductive Op where
  | field (dst source : Nat) (record member : String) (index : Nat)
  | get (dst source : Nat) (index : Vive.Core.IR.Arg)
  | textEq (a b : Nat)
  deriving Repr, Inhabited

def Op.destination : Op → Option Nat
  | .field d .. | .get d .. => some d
  | .textEq .. => none

def Op.reads : Op → List Nat
  | .field _ s .. | .get _ s (.lit _) => [s]
  | .get _ s (.reg i) => [s,i]
  | .textEq a b => [a,b]

def Op.mayFail : Op → Bool
  | .get .. | .textEq .. => true
  | .field .. => false

end Vive.HostView
