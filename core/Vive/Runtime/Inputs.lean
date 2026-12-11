-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Types
import Vive.Frontend.Names

/-! Inputs to a closed service. Grants come from its entry declaration.
The launch options select environment outcomes for the reference and native hosts. -/

namespace Vive.Runtime.Service

/-- Resources supplied by the host of a closed program. Each named FIFO end
starts open on the same empty FIFO. An omitted end starts closed. -/
structure Grants where
  slots : Nat
  ends : Channel.Rights
  publication : Bool
  transaction : Bool

structure RunOptions where
  allocation : Bool := true
  branch : Bool := true
  deny : Option (Nat × Nat) := none
  channelIO : Bool := true
  cancel : Bool := false
  deliver : Bool := true
  ack : Bool := true

def RunOptions.parse (cfg : RunOptions) : List String → Frontend.Result RunOptions
  | [] => return cfg
  | "--allocation-fails" :: rest => parse {cfg with allocation := false} rest
  | "--branch-false" :: rest => parse {cfg with branch := false} rest
  | "--cancel" :: rest => parse {cfg with cancel := true} rest
  | "--undelivered" :: rest => parse {cfg with deliver := false} rest
  | "--lost-ack" :: rest => parse {cfg with ack := false} rest
  | "--channel-io-error" :: rest => parse {cfg with channelIO := false} rest
  | "--deny" :: bank :: epoch :: rest => do
    if cfg.deny.isSome then throw "--deny may only be supplied once"
    let some b := bank.toNat? | throw "expected bank number"
    let some n := epoch.toNat? | throw "expected epoch number"
    unless b < 2^64 && n < 2^64 do throw "bank or epoch exceeds a word"
    parse {cfg with deny := some (b,n)} rest
  | flag :: _ => throw s!"invalid run option '{flag}'"

end Vive.Runtime.Service
