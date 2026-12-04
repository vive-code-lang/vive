-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Storage

/-! The physical transitions of a shared-cell provider with an owned singleton descriptor. Successful locking records the holder and obtains its payload. Only that holder can release the edited descriptor. Retiring the last share leaves the value at the root until a zero count is observed and the mutex is destroyed. -/
namespace Vive.C.Sync.Lock

open Shared (Cell)
variable {e : Choices} {h : Heap} {ptr key : UInt64} (lib : Library header text)

def held (ptr : UInt64) (actor : Option Nat := none) : Cell Buf := ⟨1,actor,full ptr⟩
def sole (ptr : UInt64) : Cell Buf := ⟨0,none,full ptr⟩

def legal (h : Shared.Heap Buf) (choice : Option UInt64) := ∀ k, choice = some k → h k = none ∧ k ≠ 0

include lib

theorem refused (safe : legal h.shared e.source.key) (reject : e.source.key = none ∨ e.source.initialized = false) :
    Served header text e h ⟨.create (full ptr),.refused⟩ h := by
  cases pick : e.source.key with
  | none =>
    simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
      Shared.created,pick,reply,guard]
  | some k =>
    have off : e.source.initialized = false := reject.resolve_left (by simp [pick])
    obtain ⟨empty,pos⟩ := safe k pick
    simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
      Shared.created,pick,off,empty,pos,reply,guard]

theorem created (empty : h.shared key = none) (pos : key ≠ 0) (pick : e.source.key = some key) (init : e.source.initialized) :
    Served header text e h ⟨.create (full ptr),.id key⟩ (h.exchange key (some (held ptr))) := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.created,pick,init,empty,pos,reply,Heap.exchange,held,guard]


theorem denied (live : h.shared key = some (held ptr)) (off : e.source.denied) :
    Served header text e h ⟨.lock key w,.refused⟩ h := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.acquired,live,off,reply,held,guard]

theorem acquired (live : h.shared key = some (held ptr)) (on_ : e.source.denied = false) (same : e.source.actor = actor) :
    Served header text e h ⟨.lock key w,.buffer (full ptr)⟩ (h.exchange key (some (held ptr (some actor)))) := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.acquired,live,on_,same,reply,Heap.exchange,held,guard]

theorem unlocked (taken : h.shared key = some (held ptr (some actor))) (same : e.source.actor = actor) :
    Served header text e h ⟨.unlock key (full ptr),.ack⟩ (h.exchange key (some (held ptr))) := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.released,taken,same,reply,Heap.exchange,held,guard]

theorem released (live : h.shared key = some (held ptr)) :
    Served header text e h ⟨.release key,.ack⟩ (h.exchange key (some (sole ptr))) := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.updated,live,reply,Heap.exchange,held,sole,guard]

theorem delayed (live : h.shared key = some (sole ptr)) (seen : e.source.observed.getD 0 ≠ 0) :
    Served header text e h ⟨.close key,.refused⟩ h := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.closed,live,seen,reply,sole,guard]

theorem closed (live : h.shared key = some (sole ptr)) (seen : e.source.observed.getD 0 = 0) :
    Served header text e h ⟨.close key,.buffer (full ptr)⟩ (h.exchange key none) := by
  simp [Served,run,provider,lib.shared.run,Shared.allowed,Shared.Request.op,Shared.Op.expected,Shared.Code.eval,
    Shared.closed,live,seen,reply,Heap.exchange,sole,guard]

end Vive.C.Sync.Lock
