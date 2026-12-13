-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Scan.Model
import Vive.Core.Reference.Library.Adapter.Formula.Reader

/-! Each diagram describes a single step at one of the entry,
    scalar, word or group checks in the authored scans. -/
namespace Vive.Core.Reference.Library.Bytes.Scan
open Adapter

variable {s : Mode} {h : Stage s}
inductive Mark where | len | pos | length (right : Bool) | byte (right : Bool) | probe (right last : Bool) | block
  deriving DecidableEq
abbrev Term := Formula Mark
abbrev Test := Formula.Test Mark
abbrev Tree := Formula.Tree Mark
def fields (x : Point h) : Mark → UInt64
  | .len => (s.length x.r).toUInt64
  | .pos => x.i.toUInt64
  | .length b => (s.source x.r b).length.toUInt64
  | .byte b => (byte (s.memory x.r) (s.source x.r b) x.i).toUInt64
  | .probe b last => (s.source x.r b).wordAt (s.memory x.r) (x.offset last) .u64le
  | .block => x.group
def val (x : Point h) (t : Term) := t.eval (fields x)
def truth (x : Point h) (t : Test) := t.run (fields x)
def read (x : Point h) (t : Tree α) := t.eval (truth x)
def len : Term := .var .len
def pos : Term := .var .pos
def offset (last : Bool) : Term := if last then len-8 else pos
def mask (t : Term) := t &&& .lit Lanes.high
def changes (s : Mode) (last : Bool) : Term :=
  let a := Formula.var (.probe false last)
  match s with | .ascii => mask a | .common => a ^^^ .var (.probe true last)
def clear : Mode → Test | .ascii => ⟨.eq,mask (.var .block),0⟩ | .common => ⟨.eq,.var .block,1⟩
def active : Test := ⟨.lt,pos,len⟩
def short : Test := ⟨.lt,len,8⟩
def first64 : Test := ⟨.lt,pos,64⟩
def front : Test := ⟨.lt,pos,len-8⟩
def size (h : Stage s) : Term := .lit h.size.toUInt64
def room (h : Stage s) : Test := ⟨.le,size h,len-pos⟩

inductive Jump (s : Mode) where
  | done (answer : Term)
  | next (stage : Stage s) (cursor length : Term)
def done (t : Term) : Tree (Jump s) := .leaf (.done t)
def more (h : Stage s) (t : Term) (n := len) : Tree (Jump s) := .leaf (.next h t n)
def probe (last : Bool) (same : Tree (Jump s)) : Tree (Jump s) :=
  .branch ⟨.eq,changes s last,0⟩ same (done (offset last+((Formula.zeros .low (changes s last)) >>> 3)))
def block (h next : Stage s) : Tree (Jump s) :=
  let finish := more next pos
  .branch (room h) (.branch (clear s) (more h (pos+size h)) finish) finish
def first : (s : Mode) → Tree (Jump s)
  | .ascii => .branch short (more .tiny 0) (.branch ⟨.le,64,len⟩ (more .probe 0) (more .large 0))
  | .common =>
    let l := Formula.var (.length false)
    let r := Formula.var (.length true)
    .branch ⟨.lt,l,r⟩ (more .start 0 l) (more .start 0 r)
def each : (s : Mode) → Tree (Jump s)
  | .ascii => .branch ⟨.le,128,.var (.byte false)⟩ (done pos) (more .tiny (pos+1))
  | .common => .branch ⟨.eq,.var (.byte false),.var (.byte true)⟩ (more .tiny (pos+1)) (done pos)
def tree : {s : Mode} → Stage s → Tree (Jump s)
  | s,.enter => first s
  | _,.start => .branch short (more .tiny 0) (probe false (more .large pos))
  | _,.probe => .branch first64 (probe false (more .probe (offset false+8))) (more .large pos)
  | s,.tiny => .branch active (each s) (done len)
  | _,.large => block .large .medium
  | _,.medium => block .medium .tail
  | _,.tail =>
    let check := fun b => probe b (more .tail (offset b+8))
    .branch active (.branch front (check false) (check true)) (done len)

def valid (x : Point h) : Jump s → Prop
  | .done t => val x t = (s.stop x.r).toUInt64
  | .next k t n => let i := (val x t).toNat
    val x n=(s.length x.r).toUInt64 ∧ k≠.enter ∧ i≤s.stop x.r ∧
      k.fits (s.length x.r) i ∧ s.length x.r-i+k.cost<x.potential

end Vive.Core.Reference.Library.Bytes.Scan
