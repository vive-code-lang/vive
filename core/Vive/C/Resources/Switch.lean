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
  let i ← (label.drop 1).toNat?
  guard (memberName i = label)
  return (⟨p,i,invoke.target⟩,rest)

private def branches : Nat → Tokens → Option (List Arm × Tokens)
  | _, .symbol "}" :: tail => some ([],tail)
  | n+1, .name "case" :: .number tag :: .symbol ":" :: ts => do
    let (calls,ts) := Destructors.actions callField ts.length ts
    let ts ← consume "break;" ts
    let (rest,tail) ← branches n ts
    return (⟨tag,calls⟩ :: rest,tail)
  | _,_ => none

def switch_ (ts : Tokens) := (consume "switch ((*p).tag) {" ts).bind (branches ts.length)

def nullableSwitch (ts : Tokens) := do
  let ts ← consume "switch ((unsigned)((*p)" ts
  let (key,ts) := Path.read ts
  let (full,ts) ← polarity ts
  let ts ← consume ") {" ts
  let ([case_],tail) ← branches ts.length ts | none
  guard (case_.tag = full)
  return (key,full,case_.calls,tail)

end Vive.C.Resources
