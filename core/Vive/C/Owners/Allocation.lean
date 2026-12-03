-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens

/-! Read a complete native allocation statement. The slot and bank
    expressions come from the worker's frame. The statement supplies
    the count, each destination and extent, and both jump targets. -/
namespace Vive.C.Owners.Allocation
open Scalar

inductive Offset where
  | literal (n : Nat)
  | native (n : Nat)
  deriving DecidableEq,Repr

def Offset.number : Offset → Nat
  | .literal n | .native n => n

def Offset.eval (maxSize : Nat) : Offset → Nat
  | .literal n => n
  | .native n => n % (maxSize+1)

inductive Store where
  | word (index : Offset)
  | memset (first count : Offset)
  deriving DecidableEq,Repr

def Store.range : Store → Nat × Nat
  | .word i => (i.number,i.number+1)
  | .memset lo n => (lo.number,lo.number+n.number)

structure Block where
  words : Nat
  banked : Bool
  stores : List Store
  granted : String
  refused : String
  deriving Repr

def Store.includes (s : Store) (i : Nat) := s.range.1 ≤ i ∧ i < s.range.2

instance : Decidable (Store.includes s i) := inferInstanceAs (Decidable (_ ∧ _))

def clearWords (data : Array (Option UInt64)) (s : Store) :=
  data.mapIdx fun i v => if s.includes i then some 0 else v

def Block.cleared (b : Block) (data : Array (Option UInt64)) := b.stores.foldl clearWords data

open Scalar.Header (consume)

private def word : Tokens → Option (Nat × Tokens)
  | .name "UINT64_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts =>
    if i < 2^64 then some (i,ts) else none
  | _ => none

private def offset : Tokens → Option (Offset × Tokens)
  | .name "vv_word_index" :: .symbol "(" :: ts => do
    let (i,.symbol ")" :: rest) ← word ts | none
    return (.native i,rest)
  | ts => do
    let (i,rest) ← word ts
    return (.literal i,rest)

private def jump : Tokens → Option (String × Tokens)
  | .name "goto" :: .name x :: .symbol ";" :: rest => some (x,rest)
  | _ => none

private def store (dest : String) (ts : Tokens) : Option (Store × Tokens) := do
  if let some rest := consume ("(memset)(" ++ dest ++ ".data +") ts then
    let (lo,rest) ← offset rest
    let (n,rest) ← offset (← consume ", 0," rest)
    return (.memset lo n,← consume "* sizeof(uint64_t));" rest)
  let (i,rest) ← offset (← consume (dest ++ ".data[") ts)
  return (.word i,← consume "] = 0;" rest)

private def stores (dest : String) : Nat → Tokens → List Store → List Store × Tokens
  | 0, ts, acc => (acc.reverse,ts)
  | k+1, ts, acc =>
    match store dest ts with
    | some (s,rest) => stores dest k rest (s :: acc)
    | none => (acc.reverse,ts)

private def invoke (dest : String) (ts : Tokens) := do
  let (n,rest) ← word (← consume ("vv_owner_overwrite(&" ++ dest ++ ",") ts)
  return (n,← consume ")" rest)

private def test (dest bank : String) (ts : Tokens) : Option (Nat × Bool × Tokens) := do
  if let some rest := consume ("vive_allocation_allowed(" ++ bank ++ ",") ts then
    let (w,rest) ← word rest
    let (n,rest) ← invoke dest (← consume (") && " ++ bank ++ "->next != UINT64_MAX &&") rest)
    guard (w == n)
    return (n,true,rest)
  let (n,rest) ← invoke dest ts
  return (n,false,rest)

def parsePrefix (dest bank : String) (ts : Tokens) : Option (Block × Tokens) := do
  let ts ← consume "if (" ts
  if let some tail := consume "!(" ts then
    let (n,banked,ts) ← test dest bank tail
    let (no,ts) ← jump (← consume "))" ts)
    let (zeros,ts) := stores dest ts.length ts []
    let ts ← if banked then consume ("vv_issue_owner(" ++ bank ++ ", &" ++ dest ++ ");") ts else some ts
    let (yes,rest) ← jump ts
    return (⟨n,banked,zeros,yes,no⟩,rest)
  let (n,ts) ← invoke dest ts
  let (yes,ts) ← jump (← consume ")" ts)
  let (no,rest) ← jump ts
  return (⟨n,false,[],yes,no⟩,rest)

def parse (dest bank : String) (ts : Tokens) : Option Block := do
  let (b,[]) ← parsePrefix dest bank ts | none
  return b

def read (dest bank source : String) := (Lexer.tokenize source).bind (parse dest bank)

end Vive.C.Owners.Allocation
