-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Syntax
import Vive.C.Storage.Parser.Control

/-!
# Expressions and updates in the parsed functions

The standard C expression parser determines member selection,
short-circuit conjunction, pointer dereference and precedence.
Translate the supported object references to named runtime fields.
-/
namespace Vive.C.Service.Runtime

namespace Parser
open Storage (Term Arguments)

def field : Term → Option Field
  | .name "blocking" => some .blocking
  | .name "vv_rt_channel_io_ok" => some .io
  | .name "value" => some .value
  | .name "word" => some .word
  | .name "decimal" => some .decimal
  | .name "out" => some .hasOut
  | .name "tx" => some .sending
  | .name "rx" => some .receiving
  | .name "ok" => some .ok
  | .name "room" => some .room
  | .deref (.name "out") => some .output
  | .field (.name "vive_queue") "tx" => some .tx
  | .field (.name "vive_queue") "rx" => some .rx
  | .field (.name "vive_queue") "full" => some .full
  | .field (.name "vive_queue") "pending" => some .pending
  | .field (.name "vive_queue") "received" => some .received
  | .field (.name "vive_channel_local") "peer_closed" => some .peerClosed
  | .field (.name "vive_channel_local") "has_last" => some .hasLast
  | .field (.name "vive_channel_local") "last" => some .last
  | .field (.name "vive_publication") "first" => some .first
  | .field (.name "vive_publication") "observed" => some .observed
  | .field (.name "vive_publication") "count" => some .count
  | _ => none

def expression : Term → Option Expr
  | .name "true" => some (.number 1)
  | .name "false" => some (.number 0)
  | .literal n => some (.number n.val.toNat)
  | .unary .logicalNot a => Expr.not <$> expression a
  | .logical true a b => do return .both (← expression a) (← expression b)
  | .binary .eq a b => do return .equal (← expression a) (← expression b)
  | .binary .lt a b => do return .less (← expression a) (← expression b)
  | t => Expr.field <$> field t

def mutex : Term → Option Monitor
  | .address (.name "vive_channel_lock") => some .channel
  | .address (.field (.name "vive_publication") "mutex") => some .publication
  | _ => none

def condition : Term → Option Monitor
  | .address (.name "vive_channel_changed") => some .channel
  | .address (.field (.name "vive_publication") "ready") => some .publication
  | _ => none

private def invoke (fn : String) (arg : Term) : Option Update :=
  match fn with
  | "vv_rt_channel_record" => Update.record <$> expression arg
  | "pthread_cond_signal" => do return .signal (← condition arg) false
  | "pthread_cond_broadcast" => do return .signal (← condition arg) true
  | _ => none

def action : Storage.Action → Option Update
  | .assign dst src | .discard (.assign dst src) => do return .assign (← field dst) (← expression src)
  | .discard (.bump dst true _) => Update.bump <$> field dst
  | .discard (.invoke fn (.cons arg .nil)) => invoke fn arg
  | _ => none

end Parser

end Vive.C.Service.Runtime
