-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Frame
import Vive.Core.Reference.Library.Body

/-! Selected lookups carry a physical position over the
    independent segment queue. The paired worker retains
    a separate index for its separator. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Lookup

def code : Bool → List Instr
  | false => [.step (.unpack 1 [5,6,7,8]) 1 1,.step (.cmp .eq (.reg 8) (.lit 0)) 2 4,
    .step (.pack 1 [5,6,7,8]) 3 3,.ret false,
    .step (.borrowCell 4 0 (.reg 6)) 5 13,.step (.borrowCell 3 4 (.reg 7)) 10 6,
    .step (.drop 4) 7 7,.step (.bin .add 6 (.reg 6) (.lit 1)) 8 8,.step (.set 7 (.lit 0)) 9 9,
    .jump 4,.step (.drop 4) 11 11,.step (.pack 2 [5,6,7,8]) 12 12,.ret true,
    .step (.pack 1 [5,6,7,8]) 14 14,.ret false]
  | true => [.step (.unpack 2 [5,6,9,10,11]) 1 1,.step (.unpack 5 [7,12]) 2 2,.step (.unpack 6 [13]) 3 3,
    .step (.cmp .eq (.reg 10) (.lit 0)) 21 4,.step (.cmp .eq (.reg 11) (.lit 0)) 5 14,
    .step (.borrowCell 8 0 (.reg 7)) 6 21,.step (.borrowCell 4 8 (.reg 12)) 7 9,
    .step (.drop 8) 8 8,.jump 17,.step (.drop 8) 10 10,.step (.bin .add 7 (.reg 7) (.lit 1)) 11 11,
    .step (.set 12 (.lit 0)) 12 12,.step (.set 13 (.lit 0)) 13 13,.step (.set 11 (.lit 1)) 14 14,
    .step (.borrowCell 4 1 (.reg 13)) 17 15,.step (.set 11 (.lit 0)) 16 16,.jump 5,
    .step (.pack 5 [7,12]) 18 18,.step (.pack 6 [13]) 19 19,.step (.pack 3 [5,6,9,10,11]) 20 20,.ret true,
    .step (.pack 5 [7,12]) 22 22,.step (.pack 6 [13]) 23 23,.step (.pack 2 [5,6,9,10,11]) 24 24,.ret false]
def locals (m : Bool) := if m then 9 else 5
abbrev Shape (q m) := Body q (code m) (locals m)
structure Point where
  row : Nat
  col : Nat
  off : Nat
  gap : Bool
namespace Point
def encode (r : Request) (c : Cursor) := Point.mk c.row c.index (c.offset r) c.place.gap
def flag (u : Point) := if u.gap then 1 else 0
def rowToken (u : Point) := Value.record [scalar u.row,scalar u.col]
def sepToken (u : Point) := Value.record [scalar u.off]
def nextRow (u : Point) := {u with gap:=false}
def bump (u : Point) := {u with row:=u.row+1}
def zero (u : Point) := {u.bump with col:=0}
def reset (u : Point) := {u.zero with off:=0}
def nextGap (u : Point) := {u.reset with gap:=true}
end Point
structure Context where
  src : Request
  mem : Memory
  dest : Value
  n : UInt64
namespace Context
variable (s : Context)
abbrev policy := s.src.rows.policy
def rows := some s.src.rows.value
def sep := some (Store.slice s.src.sep)
def point := Point.encode s.src
def token (m : Bool) (u : Point) := fields m Value.record s.dest (scalar u.row) (scalar u.col) (scalar u.off) (.word s.n) (scalar u.flag)
def full (m : Bool) (scan visit item : Option Value) := if m then #[s.rows,s.sep,scan,visit,item] else #[s.rows,scan,visit,item]
def taken (m : Bool) (u : Point) (item : Option Value) := s.full m none (s.token m u) item
def pending (m : Bool) (u : Point) (item : Option Value := none) := s.full m (s.token m u) none item
def after (m : Bool) (u : Point) (item : Option Value) (ok : Bool) := if ok then s.taken m u item else s.pending m u item
def packed (m : Bool) (u : Point) (item : Option Value) (ok : Bool) := s.after m u item ok++Array.replicate (locals m) none
def work (m : Bool) (u : Point) (row item : Option Value := none) :=
  if m then #[s.rows,s.sep,none,none,item,none,none,val u.row,row,some s.dest,word s.n,val u.flag,val u.col,val u.off]
  else #[s.rows,none,none,item,row,some s.dest,val u.row,val u.col,word s.n]
def pair (u : Point) (item : Option Value) (row sep : Bool) :=
  #[s.rows,s.sep,none,none,item,(if row then some u.rowToken else none),(if sep then some u.sepToken else none),
    (if row then none else val u.row),none,some s.dest,word s.n,val u.flag,(if row then none else val u.col),(if sep then none else val u.off)]
def result (m : Bool) (c : Cursor) := s.taken m (s.point c) (c.head.map Value.reference)
end Context
def pc (m gap : Bool) := if m then (if gap then 14 else 5) else 4
def finish (m ok : Bool) := if m then (if ok then 17 else 21) else (if ok then 11 else 2)
def index_ (m : Bool) := if m then 7 else 6
def col_ (m : Bool) := if m then 12 else 7
def inner (m : Bool) := if m then 8 else 4
def item_ (m : Bool) := if m then 4 else 3
def readRow (m : Bool) : Op := .borrowCell (inner m) 0 (.reg (index_ m))
def readItem (m : Bool) : Op := .borrowCell (item_ m) (inner m) (.reg (col_ m))
def next (m : Bool) : Op := .bin .add (index_ m) (.reg (index_ m)) (.lit 1)
abbrev held (x : Row) := some (Value.reference (Dense.box x))
end Lookup
end Joining

end Vive.Core.Reference.Library.Collection
