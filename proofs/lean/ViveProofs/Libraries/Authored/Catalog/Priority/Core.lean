-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Contract
import ViveProofs.Libraries.BinaryHeap.Guard.Pop
import ViveProofs.Libraries.BinaryHeap.Push.Worker
import ViveProofs.Libraries.BinaryHeap.Empty
import ViveProofs.Libraries.Authored.Catalog.Collection

namespace ViveProofs.Libraries.Authored.Catalog.Priority

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

structure Buffer extends Budget where
  cap : Nat
  values : Resident.Storage

structure Held extends Buffer where
  fit : values.size<UInt64.size

structure HeapAt (k : StructuralKeys.Plan) extends Buffer where
  heap : BinaryHeap.Ordered k values

open BinaryHeap in
def enter (s : Held) := s.toBudget.exact_ (Guard.start s.cap s.values) (Guard.full s.values)
  (if Guard.full s.values then Guard.opened s.cap s.values else Guard.start s.cap s.values) s.mem

def peek := reader
  ⟨"BinaryHeap.Guard.acquire","A heap with a representable length",
    "Transfers the heap to a peek guard","An empty heap is returned intact","Preserves all residents and memory"⟩
  enter (fun _ q => body? q BinaryHeap.Guard.code 2)
  (fun w s => s.toBudget.proved (BinaryHeap.Guard.acquire w.down _ _ s.fit))

def close (s : Buffer) := s.toBudget.exact_ #[some (BinaryHeap.Guard.image s.cap s.values),none]
  true #[none,some (object s.cap s.values)] s.mem
def release := reader
  ⟨"BinaryHeap.Guard.close","An owning peek guard","Returns the original heap","Always succeeds",
    "Preserves all residents and memory"⟩
  close (fun _ q => body? q BinaryHeap.Guard.closeCode 0)
  (fun w s => s.toBudget.proved (BinaryHeap.Guard.close w.down _ _))

def offer : Keyed.Model BinaryHeap.Push.Input := fun _ s =>
  ⟨s.args,s.mem,s.policy,BinaryHeap.Push.post s⟩
def push (rs : List Record) (k : Ty) := keyed rs k
  ⟨"BinaryHeap.Push.worker","A max-heap with representable capacity and a ready candidate in the declared order",
    "Appends the candidate and restores heap order by exchanging whole residents",
    "Unrepresentable growth or denied reservation keeps the heap and returns the candidate",
    "Tracks capacity and memory through vector growth"⟩
  offer BinaryHeap.Push.inspect (fun g x => BinaryHeap.Push.worker g x)

open BinaryHeap in
def remove (guard : Bool) : Keyed.Model HeapAt := fun k s =>
  if guard then s.toBudget.spec (Guard.args s.cap s.values) (Guard.post k s.cap s.values s.mem)
  else s.toBudget.spec (Pop.args s.cap s.values none) (Pop.post k s.cap s.values s.mem)

def pop (rs : List Record) (k : Ty) (guard : Bool) :=
  let name := if guard then "BinaryHeap.Guard.pop" else "BinaryHeap.Pop.worker"
  let info : Ordered.Description :=
    ⟨name,"A max-heap under the declared order, directly or in a peek guard",
      "Transfers the original root and restores heap order on the remaining residents",
      "An empty heap or guard is returned intact","Preserves capacity and memory"⟩
  if guard then keyed rs k info (remove true) BinaryHeap.Guard.inspect (fun g x => BinaryHeap.Guard.pop g x.heap x.cap)
  else keyed rs k info (remove false) BinaryHeap.Pop.inspect (fun g x => BinaryHeap.Pop.worker g x.heap x.cap)

open BinaryHeap in
def zero := Windows.mathematical Empty.plan "BinaryHeap.Empty.zero" "An empty input frame"
  "Creates a heap of length and capacity zero" "Always succeeds"
  "Keeps memory without attempting allocation" id Empty.zero Empty.exact

open BinaryHeap in
def cleared (heap : Bool) (s : Buffer) :=
  s.toBudget.exact_ (Empty.args heap s.cap s.values) true (Empty.args heap s.cap #[])
    (Compaction.Truncate.discard s.mem s.values.toList)

open BinaryHeap in
def clear (heap : Bool) :=
  let info : Ordered.Description :=
    ⟨if heap then "BinaryHeap.Empty.worker" else "BinaryHeap.Empty.clear",
     "A dense sequence of residents","Empties the sequence and releases its residents in storage order",
     "Always succeeds","Preserves capacity and records each release"⟩
  if heap then reader info (cleared true) Empty.inspect (fun g x => x.toBudget.proved (Empty.worker g _ _))
  else reader info (cleared false) Empty.clear? (fun g x => x.toBudget.proved (Empty.clear g _ _))

end ViveProofs.Libraries.Authored.Catalog.Priority
