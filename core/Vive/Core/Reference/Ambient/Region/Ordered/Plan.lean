-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Plan

/-!
An ordered matrix reduction follows its row writes with another fold. Each postlude iteration reloads the first output and its current row, invokes the same numerical leaf as the row loop, and replaces the first output.
-/

namespace Vive.Core.Reference.Ambient.Region.Ordered

open Matrix (Map Prefix)
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Formula (Run Host)

structure Tail where
  cursor : Nat
  offset : Nat
  first : Nat
  raw : Nat
  sample : Nat
  output : Nat

def Tail.lane (t : Tail) (d : Map) : Lane := ⟨1,d.layout,t.offset,t.raw,t.sample,.direct⟩

def Tail.plan (t : Tail) (d : Map) : Plan :=
  {d.inner with lanes := [t.lane d],captured := [],limit := 2,initial := .lit 1,counter := t.cursor,row := none}

def head (d : Map) (x : Input) := bits d.inner.p ((x.views 1).wordAt x.mem 0 d.layout)
def term (d : Map) (x : Input) (i : Nat) := (x.views 1).wordAt x.mem (i*d.layout.bytes) d.layout
def operation (d : Map) (env : Host σ) (x : Input) (i : Nat) :=
  IEEE.Ambient.Reduction.operation env d.inner.p d.inner.expression (head d x) [term d x i]
def write (d : Map) (x : Input) (v : IEEE.Raw d.inner.p) :=
  RepeatedStores.writeField (x.views 1) x.mem 0 (wordBits v) d.layout
def fold (d : Map) (env : Host σ) (x : Input) (i : Nat) : Nat → Run σ Memory
  | 0 => pure x.mem
  | n+1 => do
    let v ← operation d env x i
    fold d env {x with mem := write d x v} (i+1) n

def run (d : Map) (env : Host σ) (x : Input) : Run σ Memory := do
  let m ← d.fold env x (x.words 2).toNat
  fold d env {x with mem:=m} 1 ((x.words 2).toNat-1)

def Tail.point (t : Tail) (d : Map) (x : Input) (i : UInt64) : Point (t.plan d) := ⟨x,i,head d x⟩
def Tail.start (t : Tail) (d : Map) (count := Atom.index) := (t.cursor,count) :: (t.plan d).intro
def Tail.loads (t : Tail) (d : Map) : List Rule :=
  let r := t.lane d
  [.headWord t.first r,.offset r,.load r,.headValue t.first r,.decode r]
def Tail.values (t : Tail) (d : Map) := (d.inner.accumulator,Atom.before (t.lane d)) :: (t.plan d).response
def Tail.wires (t : Tail) (d : Map) := (t.output,Atom.carrier) :: t.values d
def Tail.drop (t : Tail) (d : Map) : List Rule :=
  [.dropHead (t.lane d),.drop (t.lane d),.clear,.increment]
def Tail.store (t : Tail) (d : Map) : Op := .byteStore 1 (.lit 0) (.reg t.output) d.layout

def ordered : AmbientOp → Bool
  | .expressionCall _ _ .orderedRegion => true
  | _ => false

structure Ready (t : Tail) (d : Map) (x : Input) : Prop where
  source : Matrix.Ready d x
  read : ∀ m i, i < x.words 2 → (t.lane d).fits d.inner.p {x with mem:=m} i

structure Code (t : Tail) (d : Map) (p : Checked) (q : CheckedProc) where
  rows : Prefix d p q
  call : ServiceCall (t.plan d) p q
  same : call.key = rows.cycle.key
  policy : ordered rows.cycle.op
  distinct : d.inner.next ≠ d.inner.accumulator
  begin_ : Nat
  yes : Nat
  no : Nat
  save : Nat
  resume : Nat
  failed : Nat
  end_ : Nat
  start : Walk (t.plan d) q rows.no (t.plan d).intro [.init] begin_ (t.start d)
  test : q.code[begin_]? = some (.step (t.plan d).test yes no)
  inputs : Walk (t.plan d) q yes (t.start d) (t.loads d) call.call (t.plan d).request
  wire : Walk (t.plan d) q call.cont (t.values d) [.resultBits t.output] save (t.wires d)
  output : q.code[save]? = some (.step (t.store d) resume failed)
  next : Walk (t.plan d) q resume (t.values d) (t.drop d) begin_ (t.start d .advance)
  result : Walk (t.plan d) q no (t.start d) [.alias 4 2 false] end_ d.done
  finish : q.code[end_]? = some (.ret true)

end Vive.Core.Reference.Ambient.Region.Ordered
