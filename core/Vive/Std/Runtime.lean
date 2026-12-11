-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Rules
import Vive.Protocol.Runtime
import Vive.SystemOps

/-! Link system rows, a word FIFO and optional protocols. The word bridge
updates the destination register only when the receive succeeds. -/

namespace Vive.LinkProgram

open Language

abbrev Local := System.State × Channel.Local
abbrev Shared := Unit × Channel.Queue
abbrev Event := Bool × Bool

private abbrev baseRuntime (capacity : Nat) := Link.runtime System.runtime (Channel.runtime capacity)

def received (i : Nat) : Effect Local Shared → Option (Effect Local Shared)
  | .wait => some .wait
  | .next false x g => some (.next false x g)
  | .next true (heap, loc) g => do
    let .word v ← loc.last | none
    return .next true (System.putWord heap i v, loc) g

def runtime (capacity : Nat) : Runtime Local Op Cut Event Shared where
  split := (baseRuntime capacity).split
  join := (baseRuntime capacity).join
  prim
    | .system op, x, g, e => (baseRuntime capacity).prim (.inl op) x g e
    | .channel op, x, g, e => (baseRuntime capacity).prim (.inr op) x g e
    | .sendWord block i, (heap,ch), g, e => do
      let word ← System.getWord? heap i
      (baseRuntime capacity).prim (.inr (.send block (.word word))) (heap,ch) g e
    | .recvWord block i, x, g, e =>
      ((baseRuntime capacity).prim (.inr (.recv block .word)) x g e).bind (received i)

end Vive.LinkProgram

namespace Vive.Standard

open Language

abbrev Local := LinkProgram.Local × Option AtomicLibrary.Local × Option ProtocolLibrary.Local
abbrev Event := LinkProgram.Event × Nat × ProtocolLibrary.Event
abbrev Shared (bits : Nat) := LinkProgram.Shared × Publish.Raw bits × ProtocolLibrary.Global
abbrev Territory := (List Nat × Channel.Rights) × Option Unit × Option Bool

def runtime (cap : Nat) (ticket : Publish.Ticket bits) : Runtime Local Op Cut Event (Shared bits) :=
  Link.runtime (LinkProgram.runtime cap) (Link.runtime (Frame.runtime (AtomicLibrary.runtime ticket))
    (Frame.runtime ProtocolLibrary.runtime))

def ticket : Publish.Ticket 3 := ⟨0, by decide⟩
def initial (n id : Nat) : Local := ((System.initial n,{owned := .both}),some {},some (some id))
def shared : Shared 3 := (((),{}),Publish.Raw.empty 3,{})
def territory (n : Nat) : Territory := ((List.range n,.both),some (),some true)

end Vive.Standard
