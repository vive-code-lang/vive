-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Syntax

/-!
# Service runtime critical sections

The supported functions acquire one mutex, optionally wait on its
condition variable, execute a finite sequence of updates, release
the same mutex and then return. Thread-local observations and the
publication reader have separate lock-free entry points.
-/
namespace Vive.C.Service.Runtime

inductive Monitor where
  | channel | publication
  deriving DecidableEq, Repr

inductive Field where
  | blocking | io | value | word | decimal | hasOut | sending | receiving
  | tx | rx | full | pending | received
  | peerClosed | hasLast | last
  | first | observed | count
  | ok | room | output
  deriving DecidableEq, Repr

inductive Expr where
  | field (name : Field)
  | number (value : Nat)
  | not (x : Expr)
  | both (x y : Expr)
  | equal (x y : Expr)
  | less (x y : Expr)
  deriving DecidableEq, Repr

inductive Update where
  | let_ (var : Field) (src : Expr)
  | assign (to_ : Field) (src : Expr)
  | bump (to_ : Field)
  | record (src : Expr)
  | signal (which : Monitor) (all : Bool)
  deriving DecidableEq, Repr

inductive Code where
  | end_
  | put (op : Update) (tail : Code)
  | choose (cond : Expr) (yes no : Code)
  deriving DecidableEq, Repr

structure Program where
  mutex : Option Monitor
  condition : Option Expr
  body : Code
  result : Option Expr
  deriving DecidableEq, Repr

inductive Method where
  | init | send | recv | close | closed | matches_
  | publish | acquire | read
  deriving DecidableEq, Repr

def Method.monitor : Method → Monitor
  | .publish | .acquire | .read => .publication
  | _ => .channel

def Method.symbol : Method → String
  | .init => "vv_rt_channel_init"
  | .send => "vv_rt_channel_send"
  | .recv => "vv_rt_channel_recv"
  | .close => "vv_rt_channel_close"
  | .closed => "vv_rt_channel_peer_closed"
  | .matches_ => "vv_rt_channel_matches"
  | .publish => "vv_rt_publish"
  | .acquire => "vv_rt_acquire_publication"
  | .read => "vv_rt_read_published"

def Method.result : Method → String
  | .init | .close | .read => "void"
  | _ => "bool"

def Method.parameters : Method → String
  | .init => "bool tx, bool rx"
  | .send => "bool blocking, uint64_t value"
  | .recv => "bool blocking, uint64_t *out"
  | .close => "bool tx"
  | .matches_ => "uint64_t word"
  | .publish => "const char *decimal"
  | _ => "void"

end Vive.C.Service.Runtime
