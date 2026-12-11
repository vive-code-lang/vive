-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Composition
import Vive.System.Rules
import Vive.Protocol.Rules

/-! Link the heap to a word FIFO, then add optional publication and
settlement grants. Core checks these same rules without importing the scheduler. -/

namespace Vive.LinkProgram

open Language

abbrev Ctx := System.Ctx × Channel.Rights
abbrev Cut := System.Cut × Channel.Rights

inductive Op where
  | system (op : System.Op)
  | channel (op : Channel.Op)
  | sendWord (blocking : Bool) (source : Nat)
  | recvWord (blocking : Bool) (destination : Nat)
  deriving Repr

private abbrev baseRules := Link.rules System.rules (Channel.rules .word)

def rules : Rules Ctx Op Cut where
  split := baseRules.split
  join := baseRules.join
  fits := baseRules.fits
  prim
    | .system op, t => baseRules.prim (.inl op) t
    | .channel op, t => baseRules.prim (.inr op) t
    | .sendWord _ i, (hs, ch) =>
      if hs[i]? == some .word && ch.tx then unchanged (hs,ch) else none
    | .recvWord _ i, (hs, ch) =>
      if System.writable hs i && ch.rx then some (some (hs.set i .word,ch), some (hs,ch)) else none

end Vive.LinkProgram

namespace Vive.Standard

open Language

abbrev Ctx := LinkProgram.Ctx × Option AtomicLibrary.Ty × Option ProtocolLibrary.Ty
abbrev Op := Sum LinkProgram.Op (Sum AtomicLibrary.Op ProtocolLibrary.Op)
abbrev Cut := LinkProgram.Cut × Frame.Cut Unit × Frame.Cut Unit

def rules : Rules Ctx Op Cut := Link.rules LinkProgram.rules
  (Link.rules (Frame.rules AtomicLibrary.rules) (Frame.rules ProtocolLibrary.rules))

end Vive.Standard
