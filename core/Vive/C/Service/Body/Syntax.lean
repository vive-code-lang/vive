-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Banks.Calling
import Vive.C.Mapped.Worker.Syntax
import Vive.C.Storage.Control
import Vive.C.Floating.Model
import Vive.C.Storage.Cleanup

/-!
# C labels in a closed service worker

A label may prepare zero or more deterministic effects before a
transfer, return, test or call. Both data and bank actuals name the
addresses occurring in the parsed invocation.
-/
namespace Vive.C.Service.Body
open Mapped.Body (Variable)
open Scalar (Expr)
open Mapped.Owners (Flavor)

inductive Banks where
  | none
  | vector (indices : List Nat)
  | tail (offset : Nat)
  deriving DecidableEq, Repr

inductive Actual where
  | reference (i : Nat)
  | projected (expr : Storage.Term)
  | read (i : Nat)
  | value (term : Expr)
  deriving DecidableEq, Repr

structure Call where
  symbol : String
  rows : Banks
  args : List Actual
  yes : String
  no : String
  fault : Option String := none
  tail : Bool := false
  restoreFIFO : Bool := false
  deriving DecidableEq, Repr

structure Arm where
  call : Call
  start : Vive.C.Service.Banks.Calling.Start
  deriving DecidableEq, Repr

/-- The parent's response to pthread creation. The direct form omits the
    pthread when one of the total arms has a known silent return. -/
inductive LaunchMode where
  | conditional (unstarted : String)
  | required
  | fallback
  | direct
  deriving DecidableEq, Repr

structure Fork where
  left : Arm
  right : Arm
  mode : LaunchMode
  pending : Nat
  channel : Bool
  both : String
  leftOnly : String
  rightOnly : String
  neither : String
  deriving DecidableEq, Repr

def Fork.next (f : Fork) (left right : Bool) : String :=
  if left then (if right then f.both else f.leftOnly)
  else if right then f.rightOnly else f.neither

inductive Prefix where
  | scope (visible : Storage.Bindings) (fresh : Option Nat)
  | drop (owner : Nat)
  | transfer (dst src : Nat)
  | swap (left right : Nat)
  | save (bank : Nat) (value : Expr)
  | erase (bank : Nat)
  | close (tx : Bool)
  | readPublication
  | commit (applied : Bool)
  deriving DecidableEq, Repr

inductive Request where
  | branch
  | restore (bank dst : Nat)
  | send (wait : Bool) (value : Expr)
  | receive (wait : Bool) (dst : Option Nat)
  | closed
  | last (value : Expr)
  | publish (decimal : Nat)
  | acquire
  | poll
  | submit
  | reconcile
  | abandon
  deriving DecidableEq, Repr

inductive Allocation where
  | fresh (kind : Flavor) (cleared : List (Nat × Nat))
  | values (words : List Expr)
  | grow
  deriving DecidableEq, Repr

structure Copy where
  dst : Nat
  src : Nat
  to_ : Expr
  from_ : Expr
  count : Expr
  disjoint : Bool
  deriving DecidableEq, Repr

inductive ByteOp where
  | length (src dst : Nat) (next : String)
  | load (src dst : Nat) (index : Expr) (yes : String) (no : Option String)
  deriving DecidableEq, Repr

inductive Last where
  | ret (code : Int)
  | raw (block : Scalar.Fragment)
  | floating (block : Floating.Fragment)
  | structured (block : Storage.Block)
  | invoke (call : Call)
  | fork (site : Fork)
  | bytes (op : ByteOp)
  | test (req : Request) (yes no : String)
  | allocate (bank dst : Nat) (words : Expr) (mode : Allocation) (yes no : String)
  | copy (op : Copy) (yes no : String)
  | access (op : Mapped.Owners.Operation)
  deriving DecidableEq, Repr

structure Block where
  before : List Prefix
  last : Last
  deriving DecidableEq, Repr

abbrev Proc := Scalar.Worker Block Variable

structure Function where
  symbol : String
  proc : Proc
  signed : Bool
  banked : Bool
  /-- Identities reserved for this activation. -/
  privateCount : Nat := 0
  /-- Storage follows the caller's banks only for a physical local frame. -/
  privateRows : Nat := 0
  reserved : Bool := false
  catalog : Storage.Catalog := {}
  tempCount : Nat := 0
  literals : List (Nat × Array UInt8) := []
  deriving DecidableEq, Repr

abbrev Function.types (f : Function) := f.catalog.types

abbrev Definitions := List Function

def find? (definitions : Definitions) (symbol : String) := definitions.find? (fun f => f.symbol == symbol)

end Vive.C.Service.Body
