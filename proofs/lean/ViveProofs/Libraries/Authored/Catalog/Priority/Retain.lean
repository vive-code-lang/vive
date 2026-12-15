-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.BinaryHeap.Retain.Exit

namespace ViveProofs.Libraries.Authored.Catalog.Priority.Walk

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

open BinaryHeap
open Retain (State)

def initial (s : Held) :=
  s.toBudget.exact_ #[some (object s.cap s.values),none] true
    #[none,some (State.start s.cap s.values s.fit).owner] s.mem

def start := reader
  ⟨"BinaryHeap.Retain.start","A heap with a representable length","Opens a reverse walk over all residents",
    "Always succeeds","Keeps the original storage, capacity and memory"⟩
  initial (fun _ q => body? q Retain.openCode 3)
  (fun w s => s.toBudget.proved (Retain.start w.down s.cap s.values s.fit))

structure Walk extends Budget where
  state : State

private def input := "A retain cursor with a pending prefix within the representable resident count"
private def miss := "Refuses an exhausted cursor without changes"

def kept (s : Walk) := s.toBudget.exact_ (Retain.owns s.state) (Retain.pending s.state) (Retain.owns s.state.keep) s.mem
def keep := reader ⟨"BinaryHeap.Retain.keep",input,"Shortens the pending prefix by one",miss,"Retains all residents and memory"⟩
  kept (fun _ q => body? q Retain.keepCode 3) (fun w s => s.toBudget.proved (Retain.keep w.down s.state))

def taken (s : Walk) :=
  s.toBudget.exact_ (Retain.args s.state) (Retain.pending s.state) (Retain.output s.state) s.mem
def remove := reader ⟨"BinaryHeap.Retain.remove",input,
    "Takes the last pending resident, filling its slot from the tail when necessary",
    miss,"Keeps the unvisited prefix, capacity and memory. A backfilled slot marks the heap for rebuilding"⟩
  taken (fun _ q => body? q Retain.removeCode 6) (fun w s => s.toBudget.proved (Retain.remove w.down s.state))

def dropped (s : Walk) := s.toBudget.exact_ (Retain.owns s.state) (Retain.pending s.state)
  (Retain.owns (Retain.without s.state)) (Retain.after s.state s.mem)
def discard := reader ⟨"BinaryHeap.Retain.discard",input,"Removes and releases the last pending resident",
    miss,"Keeps the unvisited prefix and capacity. Records the release and marks backfilled storage for rebuilding"⟩
  dropped Retain.discard? (fun w s => s.toBudget.proved (Retain.discard w s.state))

structure Valid (k : StructuralKeys.Plan) extends Walk where
  valid_ : Retain.Valid k state

def result : Keyed.Model Valid := fun k s => s.toBudget.spec (Retain.args s.state) (Retain.result k s.state s.mem)
def close (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Retain.close","A retain cursor with ready keys, still ordered if no slots were backfilled",
    "Returns a max-heap including unvisited residents. Only backfilled storage needs rebuilding",
    "Always succeeds","Preserves size, every survivor, capacity and memory"⟩
  result Retain.close? (fun g s => Retain.close g s.valid_)

end ViveProofs.Libraries.Authored.Catalog.Priority.Walk
