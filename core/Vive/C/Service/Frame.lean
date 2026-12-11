-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Plan
import Vive.C.Service.Report

/-!
# Input and result frames of a closed C worker

The native frame separates typed slot storage from its bank metadata.
Releases occur in order in a separate list. Collection pushes each
epoch onto the first public row with its bank, as in runtime.c. The
library reporters read the FIFO prefix, publication and transaction.
-/
namespace Vive.C.Service

structure FIFO where
  sent : List UInt64 := []
  received : Nat := 0
  rx : Bool := false
  deriving DecidableEq

def FIFO.report (c : FIFO) : Except String ChannelReport := do
  if c.received > c.sent.length then throw "FIFO receipt count exceeds the sent sequence"
  let remaining := if c.rx then [] else c.sent.drop c.received
  return ⟨c.sent,c.sent.take c.received,remaining⟩

structure Libraries where
  fifo : FIFO := {}
  publication : Option Nat := none
  applied : UInt32 := 0
  receipt : Option String := none
  deriving DecidableEq

def Libraries.publish (libs : Libraries) (out : Report) : Std.Library → Except String Report
  | .channel => do return {out with channel := some (← libs.fifo.report)}
  | .publication => .ok {out with publication := some libs.publication}
  | .transaction =>
    let receipts := libs.receipt.toList.map (17,·)
    .ok {out with transaction := some ⟨libs.applied.toNat,receipts⟩}

structure Worker where
  status : Int
  slots : List (Option UInt64)
  rows : List Row
  released : List (UInt64 × UInt64)
  libraries : Libraries

def Row.initial (n : Nat) : List Row := (List.range n).map fun i => {bank := i.toUInt64,word := some 0}

inductive InitialSlot where
  | word (bits : UInt64)
  | owner
  deriving DecidableEq

def TypeName.zero : TypeName → InitialSlot
  | .word => .word 0
  | .owner => .owner

structure Inputs where
  call : Invocation
  slots : List InitialSlot
  rows : List Row
  channel : Option (Bool × Bool)
  deriving DecidableEq

def Wrapper.input (w : Wrapper) : Inputs :=
  ⟨w.call,w.arguments.map (·.ty.zero),Row.initial w.initial,w.channel⟩

def credit (bank epoch : UInt64) : List Row → List Row
  | [] => []
  | r::rs =>
    if r.bank == bank then {r with receipts := epoch::r.receipts} :: rs
    else r::credit bank epoch rs

def collect (rows : List Row) (events : List (UInt64 × UInt64)) :=
  events.foldl (fun rs e => credit e.1 e.2 rs) rows

def replace (rows : List Row) (at_ : Nat) (f : Row → Row) : Except String (List Row) := do
  let some r := rows[at_]? | throw "row address is out of range"
  return rows.set at_ (f r)

def copy (slots : List (Option UInt64)) (rows : List Row) (assign : Nat × Nat) : Except String (List Row) := do
  let some value := slots[assign.2]? | throw "word slot address is out of range"
  replace rows assign.1 fun r => {r with word := value}

private def masked (pair : Row × Bool) : Except String Row := do
  let (r,show_) := pair
  if !show_ then return {r with word := none}
  if r.word.isNone then throw "reported slot has no defined word"
  return r

def Disclosure.read (d : Disclosure) (w : Worker) (rows : List Row) (ok : Bool) : Except String Report := do
  let mask := if ok then d.yes else d.no
  unless rows.length == d.count && d.collect == d.count && mask.length == max 1 d.count do throw "service row counts disagree"
  let copies ← d.copies.foldlM (copy w.slots) rows
  let collected := Vive.C.Service.collect copies w.released
  let visible ← (collected.zip mask).mapM masked
  d.libraries.foldlM w.libraries.publish {ok,rows := visible}

def dispose (rows : List Row) : List Row := rows.map fun r => {r with receipts := [],saved := []}

def Cleanup.execute (rows : List Row) : Cleanup → Except String (List Row)
  | .rows count => if count == rows.length then .ok (dispose rows) else .error "disposal size differs from the frame"
  | .saved i => replace rows i fun r => {r with saved := []}

end Vive.C.Service
