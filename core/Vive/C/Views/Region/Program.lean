-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Routine
import Vive.C.Views.Foreign.Protocol

/-!
# A byte worker with an optional arithmetic-region entry

The typed helper definitions and their dispatch are parsed before
the ordinary worker. At a new invocation the shape test runs on
the actual lengths and values. An accepted shape executes the
data loop and publishes its result before returning to the saved
caller. Declining the shape starts the ordinary labeled body with
the original slots, byte heap and host state.
-/

namespace Vive.C.Views.Region

open Program (Next Saved)
open Foreign (Protocol)

/-- Share each parsed dispatch with the ordinary worker reader and
    every call to the same symbol in the group. -/
structure Index (u : TranslationUnit) where
  entries : List (Definition Routine.read u)
  complete : entries = u.definitions.attach.map (definition Routine.read u)

def index (u : TranslationUnit) : Index u := ⟨_,rfl⟩

def Index.find (idx : Index u) (sym : String) : Option (Routed u sym) :=
  idx.entries.findSome? (·.select sym)

theorem Index.first (idx : Index u) (sym : String) : idx.find sym = route u sym := by
  rw [Index.find,idx.complete,List.findSome?_map]
  rfl

def fallback (u : TranslationUnit) (idx := index u) :=
  let ordinary (d : Definition Routine.read u) := (d.parsed.map Binding.ordinary).getD d.text
  {u with definitions := idx.entries.map ordinary}

def inputs (s : Slots) (heap : Heap) : Args :=
  ⟨fun i => (readWord s i).getD 0,fun i => (readView s i).getD ⟨none,0⟩,heap⟩

structure Call where
  routine : Routine
  slots : Slots
  heap : Heap
  stack : List Saved

def Call.args (c : Call) := inputs c.slots c.heap

def dispatch (u : TranslationUnit) (fresh : Bool) : Next → Option Call
  | .go w f stack => do
    guard (fresh && f.label == w.entry)
    let e ← route u w.name
    let call := Call.mk e.routine f.slots f.heap stack
    guard (call.routine.admits call.args)
    return call
  | _ => none

def published (i : Nat) (s : Slots) (result : UInt64) := s.set! i (some (.word result))
def Call.resume (call : Call) (result : Completion) :=
  Program.leave true (published call.routine.output call.slots result.word) result.heap call.stack

/-- Pushing a saved caller enters a fresh invocation. A back
    edge reaching the entry label stays within its current body. -/
def created : Next → Next → Bool
  | .go _ _ ks,.go _ _ ls => ks.length < ls.length
  | _,_ => false

abbrev move (u : TranslationUnit) (arch : ByteIO.Host) := Protocol.ambient.move (fallback u).definitions arch

inductive Trace (u : TranslationUnit) (arch : ByteIO.Host) (env : Views.Ambient.Services σ) :
    Bool → Next → σ → Next → σ → Prop where
  | refl : Trace u arch env fresh target st target st
  | next (miss : dispatch u fresh target = none) (fetched : move u arch target = some op)
      (ran : Scalar.Foreign.Step env.host op st n mid) (after : Trace u arch env (created target n) n mid out last) :
      Trace u arch env fresh target st out last
  | fast {call : Call} {result : Completion} (hit : dispatch u fresh target = some call)
      (ran : call.routine.exec arch call.args env.numeric st result mid)
      (after : Trace u arch env false (call.resume result) mid out last) : Trace u arch env fresh target st out last

def start (u : TranslationUnit) (sym : String) (args : Slots) (heap : Heap) :=
  Views.Provider.start (fallback u).definitions sym args heap

end Vive.C.Views.Region
