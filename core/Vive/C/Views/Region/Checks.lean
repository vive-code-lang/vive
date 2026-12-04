-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Syntax

/-!
Read the complete body of a compressed, read-only shape walk. Each extent test must use the same view twice and the offset produced by its preceding multiplication. Both divisors come directly from the helper and must be positive.
-/

namespace Vive.C.Views.Region

open Floating.Ambient.Reader

namespace Parser

def reject (test : Read α) : Read α := do
  keyword "if"
  let a ← paren test
  booleanReturn false
  return a

private def upper (params : Params) := reject do
  let x ← integer params
  punct ">"
  return (x,← word)

private def quotient (id_ : Nat) := reject do
  expect s!"preceding > v{id_} /"
  let n ← word
  guard (n ≠ 0)
  return n

private def extent (place : Nat) := reject do
  expect s!"v{place} >"
  let n ← indexed "n"
  expect s!"|| n{n} - v{place} <"
  let bytes ← number
  guard (bytes < 2^31)
  return (n,bytes.toUInt64)

private def stream (params : Params) (locals : List Nat) (rank : Nat) : Read Stream := do
  let prior ← quotient rank
  let maximum ← reject (reg rank *> punct ">" *> word)
  let off ← index
  guard (off ∈ locals ∧ off ≠ rank)
  expect s!"= v{rank} *"
  let stride ← word
  punct ";"
  let div ← quotient off
  let (len,width) ← extent off
  inside params .length len
  return ⟨off,len,prior,maximum,stride,div,width⟩

def initRank (params : Params) : Read (Nat × Integer) := do
  let rank ← index
  punct "="
  let start ← integer params
  punct ";"
  return (rank,start)

private def beginWalk (params : Params) (rank : Nat) : Read Nat := do
  expect s!"if (v{rank} <"
  let stop ← index
  inside params .word stop
  expect ") {"
  expect s!"const uint64_t preceding = v{stop} - v{rank} - 1; v{rank} = v{stop} - 1;"
  return stop

def shape : Read Shape := do
  let (fn,params) ← declaration
  guard (params.all fun (k,_) => k == .length || k == .word)
  let locals ← many (keyword "uint64_t" *> index <* punct ";")
  guard (unique (params.map Prod.snd ++ locals))
  let checks ← many (upper params)
  let (rank,start) ← initRank params
  guard (rank ∈ locals)
  let stop ← beginWalk params rank
  let streams ← many (stream params locals rank)
  advance rank
  expect "} goto finished; finished: return true; }"
  return ⟨fn,params,checks,rank,start,stop,streams⟩

end Parser

end Vive.C.Views.Region
