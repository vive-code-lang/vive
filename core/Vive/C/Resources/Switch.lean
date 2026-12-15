-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Types
import Vive.C.Destructors
import Vive.C.Scalar.Header.Tokens

/-! An explicit discriminant selects one case of the emitted destructor.
Each case retains its actual field selectors in call order and ends
at the corresponding break. -/
namespace Vive.C.Resources

open Scalar (Tokens)
open Scalar.Header (consume)

structure FieldCall where
  base : String
  position : Nat
  callee : String
  deriving Repr,DecidableEq

structure Arm where
  tag : Nat
  calls : List FieldCall
  deriving Repr,DecidableEq

def callField (ts : Tokens) : Option (FieldCall × Tokens) := do
  let (invoke,rest) ← Destructors.call ts
  let ⟨.field (.deref (.name p)) label,true⟩ := invoke.arg | none
  let i ← memberIndex? label
  return (⟨p,i,invoke.target⟩,rest)

private def branch (ts : Tokens) : Option (Arm × Tokens) := do
  let .name "case" :: .number tag :: .symbol ":" :: rest := ts | none
  let (calls,tail) := Scalar.TokenReader.many callField rest
  return (⟨tag,calls⟩,← consume "break;" tail)

private def branches (ts : Tokens) : Option (List Arm × Tokens) := do
  let (arms,.symbol "}" :: tail) := Scalar.TokenReader.many branch ts | none
  return (arms,tail)

def switch_ (ts : Tokens) := (consume "switch ((*p).tag) {" ts).bind branches

def nullableSwitch (ts : Tokens) := do
  let ts ← consume "switch ((unsigned)((*p)" ts
  let (key,ts) := Path.read ts
  let (full,ts) ← polarity ts
  let ts ← consume ") {" ts
  let ([case_],tail) ← branches ts | none
  guard (case_.tag = full)
  return (key,full,case_.calls,tail)

end Vive.C.Resources
