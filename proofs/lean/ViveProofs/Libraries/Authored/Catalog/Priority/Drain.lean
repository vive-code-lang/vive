-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.BinaryHeap.Drain.Close

namespace ViveProofs.Libraries.Authored.Catalog.Priority.Draining

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

open BinaryHeap
open Reference.Library.VectorInto (Request Sized)

private def buffer (s : Held) : Reference.Library.VectorInto.Start := ⟨s.cap,s.values,s.mem,s.policy⟩
def opened (s : Held) := s.toBudget.exact_ (Drain.initial (buffer s)) true (Drain.opened (buffer s)) s.mem
def start := reader
  ⟨"BinaryHeap.Drain.start","A heap with a representable length","Moves all residents to a drain in storage order",
    "Always succeeds","Keeps the capacity and memory"⟩
  opened Drain.inspect (fun w s => s.toBudget.proved (Drain.start w (buffer s) s.fit))

private def budget (x : Request) : Budget := ⟨x.mem,x.policy⟩
def taken (back : Bool) (x : Request) :=
  let v := Reference.Library.VectorInto.visit back x.value
  (budget x).exact_ (Drain.pair x) v.2.isSome (Drain.out x.cap v) x.mem

def next (back : Bool) := reader
  ⟨"BinaryHeap.Drain.pop","A heap drain","Takes the "++(if back then "last" else "first")++" unread resident",
    "Refuses an exhausted drain without changes","Keeps the other residents, capacity and memory"⟩
  (taken back) (Drain.pop? back) (fun w x => (budget x).proved (Drain.pop w x))

def finished (x : Sized) :=
  (budget x.val).exact_ (Drain.pair x.val) (Drain.empty x.val) (Drain.closed x.val (Drain.empty x.val)) x.val.mem
def finish := reader
  ⟨"BinaryHeap.Drain.finish","A drain with a representable unread length","Returns the heap when the drain is exhausted",
    "Refuses remaining residents and returns the drain intact","Keeps capacity and memory"⟩
  finished Drain.finish? (fun w x => (budget x.val).proved (Drain.finish w x))

def released (x : Request) :=
  (budget x).exact_ (Drain.pair x) true (Drain.restored x) (Reference.Library.VectorDrain.discard x.mem x.value.unread)
def close := reader
  ⟨"BinaryHeap.Drain.close","A drain with disposable residents","Returns the heap, releasing unread residents front to back",
    "Always succeeds","Keeps capacity and records each release"⟩
  released Drain.close? (fun w x => (budget x).proved (Drain.close w x))

end ViveProofs.Libraries.Authored.Catalog.Priority.Draining
