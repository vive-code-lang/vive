-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.Core.Effects

/-- A policy applies to the indicated input and its projections. Field
    names are resolved after substitution of the callee's type arguments. -/
structure Permit where
  effect : String
  slot : Nat
  fields : List String
  deriving Inhabited, DecidableEq, Repr, Hashable

def Permit.spelling (p : Permit) :=
  p.effect ++ "@" ++ String.intercalate "." (toString p.slot :: p.fields)

def parsePermit (names : List String) (spec : String) : Except String Permit := do
  let [label,path] := spec.splitOn "@" | throw "expected effect@input[.field]"
  let root :: fields := path.splitOn "." | throw "missing resource path"
  let some i := root.toNat? <|> names.findIdx? (· == root) | throw s!"unknown policy input '{root}'"
  unless (label.splitOn ".").all (Identifier.valid ·) && fields.all (Identifier.valid ·) do
    throw s!"invalid effect or field in '{spec}'"
  return ⟨label,i,fields⟩

def callSpelling (limit : List Permit) :=
  "call.permit[" ++ String.intercalate "," (limit.map Permit.spelling) ++ "]"

def parseLimit (op : String) (args : List String) : Except String (List Permit) := do
  unless op.startsWith "call.permit[" && op.endsWith "]" do throw "expected call.permit[...]"
  let items := (op.drop 12).dropRight 1
  if items.isEmpty then return []
  (items.splitOn ",").mapM (parsePermit args)

inductive Policy where
  | allows (effects : List Permit)
  | deadlockFree
  deriving Inhabited, DecidableEq, Repr, Hashable

/-- Trusted provider contracts distinguish external waits from a closed
    vocabulary of lock and capacity-one channel transitions. -/
inductive Wait where
  | unknown | immediate | newLock | lock | unlock | open | send | receive | closeSend | closeReceive
  deriving DecidableEq, Repr, Inhabited, Hashable

def Wait.parse (effect : String) : Wait := match effect with
  | "lock.new" => .newLock | "lock.acquire" => .lock | "lock.release" => .unlock
  | "channel.open" => .open
  | "channel.send" | "channel.select" => .send
  | "channel.recv" | "channel.offer" => .receive
  | "channel.end_send" => .closeSend | "channel.end_recv" => .closeReceive
  | "pure" => .immediate
  | _ => .unknown

structure Provider where
  effect : String
  slot : Option Nat
  wait : Wait
  mode : Option Nat
  deriving Repr, Inhabited

/-- Formal paths compose through projections, moves and repacking. A fresh
    identity includes the call path to the allocation, local to one invocation. -/
inductive Identity where
  | unknown
  | input (slot : Nat) (fields : List Nat)
  | fresh (sites : List Nat)
  | literal (n : Nat)
  deriving Inhabited, DecidableEq, Repr, Hashable

abbrev Value := List (List Nat × Identity)

structure Event where
  label : String
  resource : Identity
  wait : Wait
  mode : Identity
  payload : String := ""
  deriving Inhabited, DecidableEq, Repr, Hashable

inductive Node where
  | next (targets : List Nat)
  | ret (success : Bool)
  | act (event : Event) (yes no : Nat)
  | call (target yes no : Nat)
  | join (left right : Nat) (exits : List Nat)
  deriving Inhabited, Repr

/-- Mandatory effects and returned identities survive an opaque object
    boundary. Only procedures with known waits need an ordered projection. -/
structure Flow where
  yes : Option (Array Value)
  no : Option (Array Value)
  effects : List Event := []
  waits : Array Node := #[]
  deriving Inhabited, Repr

end Vive.Core.Effects
