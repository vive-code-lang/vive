-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Checks
import Vive.C.Views.Region.Data
import Vive.C.Floating.Ambient.Formula.Expression

/-!
# The sequence of typed loads and bitcasts in a native reduction

The saved element index and the multiply both use the induction
variable. Indexing the packed alias must read the same element.
The named endian conversion determines the order of these bytes;
its width agrees with the alias and the floating bitcast.
-/

namespace Vive.C.Views.Region

open IEEE
open Floating.Ambient.Reader

namespace Parser

def uint (p : Precision) := "uint" ++ toString p.width ++ "_t"
def fromBits (p : Precision) := "vv_ieee_f" ++ toString p.width
def toBits (p : Precision) := "vv_ieee_bits" ++ toString p.width

def packedAlias (p : Precision) : Read String := do
  keyword "typedef"
  keyword (uint p)
  let alias ← name
  guard (Scalar.Lexer.identifier alias)
  expect "__attribute__((aligned(1), may_alias));"
  return alias

private def typed (p : Precision) : Read (Kind × Nat) := do
  keyword (if p == .binary32 then "float" else "double")
  let i ← index
  punct ";"
  return (.scalar p,i)

private def localWord : Read (Kind × Nat) := do
  keyword "uint64_t"
  let i ← index
  punct ";"
  return (.word,i)

private def isOut : Kind → Bool
  | .output _ => true
  | _ => false

structure Scope where
  p : Precision
  alias : String
  params : Params
  locals : Params
  saved : List Nat

def scope (p : Precision) (alias : String) (params : Params) : Read Scope := do
  let locals ← many (typed p <|> localWord)
  let saved ← many (keyword "uint64_t" *> indexed "e" <* punct ";")
  let args := params.filter (fun a => !(isOut a.1))
  guard (unique ((args ++ locals).map Prod.snd) && unique saved)
  return ⟨p,alias,params,locals,saved⟩

def place (vars : Params) (k : Kind) : Read Nat := do
  let i ← index
  inside vars k i
  return i

def float (s : Scope) := place s.locals (.scalar s.p)

def initial (s : Scope) : Read (Nat × Integer) := do
  let i ← float s
  punct "="
  let direct := Integer.port <$> place s.params (.scalar s.p)
  let raw := keyword (fromBits s.p) *> paren (integer s.params)
  let x ← direct <|> raw
  punct ";"
  return (i,x)

private def scale (s : Scope) (rank : Nat) : Read (Nat × Nat) := do
  let saved ← indexed "e"
  guard (saved ∈ s.saved)
  expect s!"= v{rank};"
  let offset ← place s.locals .word
  guard ((← multiplier rank) == (bytes s.p).toUInt64)
  return (saved,offset)

private def order_ : Read Bool :=
  (keyword "VV_LITTLE_WORD" *> pure false) <|> (keyword "VV_BIG_WORD" *> pure true)

def element (s : Scope) (rank : Nat) : Read Load := do
  let (saved,offset) ← scale s rank
  let raw ← place s.locals .word
  punct "="
  let big ← order_
  expect s!"({s.p.width}, ((const {s.alias} *)(const void *)"
  let stream ← indexed "p"
  inside s.params .data stream
  expect s!")[e{saved}]);"
  return ⟨stream,big,offset,raw⟩

def castSample (s : Scope) (x : Load) : Read Sample := do
  let value ← float s
  expect s!"= {fromBits s.p}(v{x.raw});"
  return ⟨x,value,none⟩

def samples (s : Scope) (rank : Nat) : Read (List Sample) := do
  let reads ← many do
    let shift ← location s.params (s.locals.filterMap (fun (kind,id_) => if kind == .word then some id_ else none)) rank
    let get ← element s (shift.elim rank (·.dest))
    pure (get,shift)
  guard (!reads.isEmpty)
  reads.mapM fun (read,shift) => do
    let v ← castSample s read
    return {v with shift}

end Parser

end Vive.C.Views.Region
