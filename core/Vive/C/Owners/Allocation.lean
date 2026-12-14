-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Reader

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

open Read

def offset : Read Offset := do
  if ← accept "vv_word_index(" then return .native (← wordConstant <* skip ")")
  return .literal (← wordConstant)

private def store (slot : Read Unit) : Read Store := do
  let fill ← accept "(memset)("
  slot
  if fill then
    let lo ← after ".data +" offset
    let n ← after ", 0," offset
    skip "* sizeof(uint64_t));"
    return .memset lo n
  return .word (← after ".data[" offset <* skip "] = 0;")

private def invoke (slot : Read Unit) : Read Nat := do
  skip "vv_owner_overwrite(&"
  slot
  after "," wordConstant <* skip ")"

private def request (bank : Read Unit) : Read Nat := do
  skip "vv_rt_allocation_allowed("
  bank
  let n ← after "," wordConstant
  skip ") &&"
  bank
  skip "->next != UINT64_MAX &&"
  return n

def parsePrefix (dest bank : String) : Read Block := do
  skip "if ("
  let slot := skip dest
  if ← accept "!(" then
    let row := skip bank
    let limit ← optional (request row)
    let n ← invoke slot
    guard (limit.all (· == n))
    let no ← target "))"
    let zeros ← many (store slot)
    if limit.isSome then
      skip "vv_issue_owner("
      row
      skip ", &"
      slot
      skip ");"
    return ⟨n,limit.isSome,zeros,← Parser.jump,no⟩
  let n ← invoke slot
  return ⟨n,false,[],← target ")",← Parser.jump⟩

def parse (dest bank : String) := Read.complete (parsePrefix dest bank)

def read (dest bank source : String) := (Lexer.tokenize source).bind (parse dest bank)

end Vive.C.Owners.Allocation
