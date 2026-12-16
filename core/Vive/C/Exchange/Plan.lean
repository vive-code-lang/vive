-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Parser

/-! Connect a parsed statement to an indexed operation by the actual
test and by the ordered leaf paths of the exchanged residents. -/
namespace Vive.C.Exchange
open Scalar (Place Expr)
open Compaction.Rearrange (Leaf)

def load (p : Place) := Expr.load (.outer p)
def len (p : Place) := load (.field p "len")
def lt := Expr.binary .lt
def le := Expr.binary .le
def sub := Expr.binary .sub
def add := Expr.binary .add
def loopLo := load (.name "lo")
def loopN := load (.name "n")
def loopK := load (.name "k")
def low := add loopLo loopK
def high := sub (sub (add loopLo loopN) (.literal .int 1)) loopK

abbrev Anchor := Option (Expr × Expr)

inductive Action where
  | exchange (i : Expr) (other : Place) (fixed : Option Nat)
  | field (i : Expr) (position : Nat) (other : Place)
  | swap (i j : Expr) (span : Anchor)
  | reverse (first count : Expr)
  deriving Repr, DecidableEq

structure Plan where
  store : Place
  element : String
  action : Action
  deriving Repr, DecidableEq

def rangeTest (n lo width : Expr) := Expr.andAlso (le lo n) (le width (sub n lo))

def swapTest (n i j : Expr) (a : Anchor) :=
  let direct := Expr.andAlso (lt i n) (lt j n)
  match a with
  | none => direct
  | some (lo,width) =>
    let also := Expr.andAlso (rangeTest n lo width) (lt (sub i lo) width)
    .orElse (.andAlso also (lt (sub j lo) width)) direct

def Plan.guard_ (p : Plan) : Condition :=
  let n := len p.store
  match p.action with
  | .exchange i _ fixed => .compare (lt i (fixed.elim n (fun size => .literal .int size)))
  | .field i .. => .present "vv_slots_has" p.store i
  | .swap i j span => .compare (swapTest n i j span)
  | .reverse first count => .compare (rangeTest n first count)

def Plan.places (p : Plan) : Home × Home :=
  let cast := if p.action matches .exchange _ _ (some _) then none else some p.element
  let cell := Home.cell cast p.store
  match p.action with
  | .exchange i other _ => (cell i,.var other)
  | .field i position other => ((cell i).extend [memberName position],.var other)
  | .swap i j _ => (cell i,cell j)
  | .reverse .. => (cell low,cell high)

def Plan.body (p : Plan) (fields : List Leaf) : Body :=
  let (x,y) := p.places
  let ops := fields.map (assignment x y)
  match p.action with
  | .reverse i n => .reverse i n ops
  | _ => .single ops

def Plan.block (p : Plan) (fields : List Leaf) (yes no : String) (snapshot : Bool) : Block :=
  ⟨p.guard_,p.body fields,yes,no,if snapshot then some p.element else none⟩

def Plan.type? (p : Plan) (ts : Resources.Types) : Option String :=
  match p.action with
  | .field _ i _ => do
    let .product fields ← ts.lookup p.element | none
    fields[i]?
  | _ => some p.element

structure Match (types : Resources.Types) (p : Plan) (b : Block) (yes no : String) where
  words : Compaction.Rearrange.Exchange
  element : p.type? types = some words.element
  layout : words.Complete types
  instruction : ∃ snapshot, b = p.block words.leaves yes no snapshot

def Match.check (ts : Resources.Types) (p : Plan) (b : Block) (yes no : String) :
    Option (Match ts p b yes no) := do
  match found : p.type? ts with
  | none => none
  | some name =>
    let e ← Compaction.Rearrange.exchange? ts name
    if ok : b = p.block e.val.leaves yes no b.snapshot.isSome then
      return ⟨e.val,by rw [found,e.property.1],e.property.2,_,ok⟩
    none

end Vive.C.Exchange
