-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Syntax
import Vive.C.Objects.Group.Bindings
import Vive.Core.Native.ObjectC.Selection

namespace Vive.C.Objects.Bulk
open Machine (Code Block)
open Scalar (Place Expr)
open Core.Native

inductive Reaches (c : Code) (b : Group.Statement) : String → Prop where
  | here (hit : Group.lookup c l = some b) : Reaches c b l
  | jump (hit : Group.lookup c l = some (.atom (.jump next))) (path : Reaches c b next) : Reaches c b l

def load (p : Place) : Expr := .load (.outer p)
def Gate.branch (g : Gate) (start : String) : Block :=
  .branch (.binary .lt (load g.index) g.limit) start g.finish

structure Counter (c : Code) (g : Gate) where
  (limit tmp : Place)
  (cursor bound temp src dst : Nat)
  (start store inc back failWrite : String)
  shape : Core.ObjectShape
  printable : ObjectC.Printable shape
  plain : shape.bytePlain
  width : shape.layout.size = g.width
  positive : 0 < g.width
  indexDirect : ¬ (g.index matches .field ..)
  limitDirect : ¬ (limit matches .field ..)
  tempDirect : ¬ (tmp matches .field ..)
  limitEq : g.limit = load limit
  iHome : Machine.index c.worker.vars g.index = some cursor
  lHome : Machine.index c.worker.vars limit = some bound
  tHome : Machine.index c.worker.vars tmp = some temp
  sHome : Machine.index c.worker.vars g.src = some src
  dHome : Machine.index c.worker.vars g.dst = some dst
  iWord : Machine.numeric c.worker.vars g.index = some .u64
  lWord : Machine.numeric c.worker.vars limit = some .u64
  tKind : Machine.numeric c.worker.vars tmp = (ObjectC.stage shape).map Machine.ctype
  fresh : cursor ≠ temp ∧ cursor ≠ bound ∧ cursor ≠ src ∧ cursor ≠ dst ∧ temp ≠ bound ∧ temp ≠ src ∧ temp ≠ dst
  privateTmp : c.worker.params.length ≤ temp
  first : Group.lookup c g.header = some (.atom (g.branch start))
  write : Reaches c (.atom (.object (.write tmp ⟨⟨g.dst,load g.index⟩,failWrite⟩ g.width (ObjectC.stage shape) (ObjectC.block shape).moves inc))) store
  advance : Reaches c (.atom (.assign g.index (.binary .add (load g.index) (.literal .u64 1)) back)) inc
  again : Reaches c (.atom (g.branch start)) back
  done : Reaches c (.atom (.ret true)) g.finish

structure Cycle (c : Code) (g : Gate) extends Counter c g where
  copy : g.fill = none
  failRead : String
  mode : ObjectC.LoadMode
  read : Reaches c (.atom (.object (.read tmp ⟨⟨g.src,load g.index⟩,failRead⟩ g.width (ObjectC.copies mode shape) (ObjectC.block shape).checks store))) start

structure SliceCycle (c : Code) (g : Gate) extends Counter c g where
  copy : g.fill = none
  ty : String
  ref : Nat
  (next failRead : String)
  object_ : Storage.named ty = none
  aggregate : ObjectC.stage shape = none
  privateRef : c.worker.params.length ≤ ref
  distinct : ref ≠ cursor ∧ ref ≠ bound ∧ ref ≠ dst ∧ ref ≠ src ∧ ref ≠ temp
  refRead : Reaches c (.local_ (.sequence (.item ref ⟨⟨src,false,0,"vv_slice"⟩,none,g.width,ty⟩
    (load g.index) next failRead))) start
  read : Reaches c (.local_ (.copy temp ⟨ref,true,0,ty⟩ g.width none store)) next

structure Fill (c : Code) (g : Gate) extends Counter c g where
  ty : String
  fill : g.fill = some ty
  object_ : Storage.named ty = none
  aggregate : ObjectC.stage shape = none
  read : Reaches c (.local_ (.copy temp ⟨src,false,0,ty⟩ g.width none store)) start

inductive Loop (c : Code) (g : Gate)
  | copy (p : Cycle c g)
  | slice (p : SliceCycle c g)
  | fill (p : Fill c g)

def Loop.counter : Loop c g → Counter c g
  | .copy p => p.toCounter
  | .slice p => p.toCounter
  | .fill p => p.toCounter

def Loop.temps : Loop c g → List Nat
  | .slice p => [p.temp,p.ref]
  | p => [p.counter.temp]

def Plain : Option Group.Statement → Prop
  | some (.call ..) | some .fault => False
  | _ => True

inductive Site (label header : String) : Option Group.Statement → Option Group.Statement → Prop where
  | same (b) : Site label header b b
  | jump : Site label header (some (.atom (.jump label))) (some (.atom (.jump header)))
  | assign (p e) : Site label header (some (.atom (.assign p e label))) (some (.atom (.assign p e header)))

structure Pair (h c : Code) where
  label : String
  gate : Gate
  parsed : readGate h.worker = some (label,gate)
  signed : h.signed = c.signed
  params : h.worker.params = c.worker.params
  locals : h.worker.locals = c.worker.locals
  entry : h.worker.entry = c.worker.entry
  cold : Group.lookup c label = none
  absent : Group.lookup h label = none
  site : ∀ l, l ≠ label → Site label gate.header (Group.lookup h l) (Group.lookup c l)
  plain : ∀ l, Plain (Group.lookup c l)
  coldDone : Reaches c (.atom (.ret true)) gate.finish
  done : Reaches h (.atom (.ret true)) gate.finish

structure Transfer (h c : Code) extends Pair h c where
  cycle : Loop c gate

theorem Pair.vars (p : Pair h c) : h.worker.vars = c.worker.vars := by
  rw [Scalar.Worker.vars,Scalar.Worker.vars,p.params,p.locals]

end Vive.C.Objects.Bulk
