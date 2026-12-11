-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.Surface.Types.Basic

namespace Vive.Surface.Intrinsic

/-- Recognize a built-in without materializing its numeric bounds. -/
def integer? (name : String) : Option Core.IntRep :=
  if name == "word" then some Core.IntDomain.word.rep else Core.IntRep.ofName? name

def boolean (name : String) := name == "Bool" || name == "bool"

def view? : String → Option ViewKind
  | "Bytes" | "bytes" => some .bytes
  | "Words" | "words" => some .words
  | _ => none

inductive Binding where
  | alias (target : Ty)
  | integer (rep : Core.IntRep)

def Binding.type (name : String) : Binding → Ty
  | .alias target => target
  | .integer _ => .named name

/-- A declaration shadows only its own spelling. Keep the physical Word
    identity for both spellings unless a nominal Word occupies that name. -/
def lookup? (name : String) (declared : String → Bool := fun _ => false) : Option Binding := do
  if declared name then none
  if boolean name then return .alias (.named "Bool")
  if let some kind := view? name then return .alias (.view kind)
  if name == "word" && !declared "Word" then return .alias (.named "Word")
  if name == "Word" then return .integer Core.IntDomain.word.rep
  return .integer (← integer? name)

end Vive.Surface.Intrinsic
