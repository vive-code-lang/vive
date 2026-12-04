-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Storage
import Vive.C.Scalar.Parser

/-! Read the private word declarations and compound updates of a
    generated loop. References to earlier declarations follow lexical
    order. The continuation is the actual C jump after the batch. -/
namespace Vive.C.Views.Motion
open Scalar (Expr Place Tokens)
open Scalar.Parser (expression jump)

def declared (scope : String) (n : Nat) (key : Place) :=
  (ordinal key).any fun i => i < n && key == place scope i

private def available (scope : String) (n : Nat) (x : Expr) :=
  (Scalar.Motion.sources x).all fun p => (ordinal p).isNone || declared scope n p

private def collect (scope : String) (start : Bool) : Nat → Nat → List Write → Tokens → Option (Batch × Tokens)
  | fuel+1,len,out,.name "uint64_t" :: .name id :: .symbol "=" :: ts => do
    guard (start && Place.name id == place scope len)
    let (rhs,.symbol ";" :: rest) ← expression {} ts | none
    guard (available scope len rhs)
    collect scope start fuel (len+1) (⟨.name id,rhs⟩ :: out) rest
  | fuel+1,len,out,.name id :: .symbol "+=" :: ts => do
    let key := Place.name id
    guard (!start && declared scope len key)
    let (rhs,.symbol ";" :: rest) ← expression {} ts | none
    guard (available scope len rhs)
    collect scope start fuel len (⟨key,.binary .add (.load (.outer key)) rhs⟩ :: out) rest
  | _,len,out,ts => do
    let (label,rest) ← jump ts
    return (⟨scope,len,start,out.reverse,label⟩,rest)

def initial (scope : String) (ts : Tokens) := collect scope true ts.length 0 [] ts
def increment (scope : String) (len : Nat) (ts : Tokens) := collect scope false ts.length len [] ts

end Vive.C.Views.Motion
