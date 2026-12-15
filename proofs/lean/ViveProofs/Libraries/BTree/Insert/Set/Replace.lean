-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Set.Worker
import ViveProofs.Libraries.BTree.Insert.Vacant.Exchange
import ViveProofs.Libraries.BTree.Insert.Vacant.Worker
import ViveProofs.Libraries.BTree.Entry.Ticket.Close

namespace ViveProofs.Libraries.BTree.Insert.Set.Replace

open Vive.Core Reference Library IndexedSort
open Entry.Ticket.Exchange (updated)

def code (search add close : String) : List Instr :=
  [.step (.unpack 0 [7]) 1 1,
   .step (.call search [] [7, 1, 3, 4] []) 2 6,
   .step (.inject 5 1 [3]) 3 3,
   .step (.move 5 2) 4 4,
   .step (.pack 0 [7]) 5 5,
   .ret true,
   .step (.set 6 (.lit 0)) 7 7,
   .step (.call add [] [4, 6, 7] []) 8 11,
   .step (.inject 2 0 []) 9 9,
   .step (.pack 0 [7]) 10 10,
   .ret true,
   .step (.call close [] [4, 7, 1] []) 12 12,
   .step (.pack 0 [7]) 13 13,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  lookup : Target p
  put : Target p
  finish : Target p
  body : Body q (code lookup.name put.name finish.name) 5
  search : Entry.Ticket.Exchange.Layout p lookup.proc key
  add : Vacant.Layout p put.proc key
  close : Entry.Ticket.Vacant.Layout finish.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let a ← target p q 1
  let b ← target p q 7
  let c ← target p q 11
  let body ← body? q (code a.name b.name c.name) 5
  let last ← body? c.proc Entry.Ticket.Vacant.code 2
  return ⟨a,b,c,body.down,← Entry.Ticket.Exchange.inspect p a.proc key,← Vacant.inspect p b.proc key,last.down⟩

def input (v : Arena) (k : Value) := #[some (value v),some k,none]
def displaced (k : Option Value) : Value := .record (match k with | none => [.word 0] | some x => [.word 1,x])
def output (v : Arena) (k : Option Value) := #[some (value v),none,some (displaced k)]

inductive Result (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Bool → Slots → Memory → Prop where
  | replaced (yes : x.rank=some i) (ready : Available (updated x yes)) :
      Result x pol m true (output (updated x yes) (some (v.key i))) m
  | added (done : Map.Outcome x (.word 0) pol m .strict .added u after) : Result x pol m true (output u none) after
  | denied (no : Map.Outcome x (.word 0) pol m .strict .denied u after) : Result x pol m false (input u x.needle) after

end ViveProofs.Libraries.BTree.Insert.Set.Replace
