-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Syntax
import Vive.Core.Native.ObjectC.Selection

namespace Vive.C.Objects.Bulk
open Machine (Code Block)
open Scalar (Place Expr)
open Core.Native

inductive Reaches (c : Code) (b : Block) : String → Prop where
  | here (hit : c.fetch l = some b) : Reaches c b l
  | jump (hit : c.fetch l = some (.jump next)) (path : Reaches c b next) : Reaches c b l

def load (p : Place) : Expr := .load (.outer p)
def Gate.branch (g : Gate) (start : String) : Block :=
  .branch (.binary .lt (load g.index) g.limit) start g.finish

structure Cycle (c : Code) (g : Gate) where
  (limit tmp : Place)
  (cursor bound temp src dst : Nat)
  (start store inc back failRead failWrite : String)
  shape : Core.ObjectShape
  mode : ObjectC.LoadMode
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
  first : c.fetch g.header = some (g.branch start)
  read : Reaches c (.object (.read tmp ⟨⟨g.src,load g.index⟩,failRead⟩ g.width (ObjectC.copies mode shape) (ObjectC.block shape).checks store)) start
  write : Reaches c (.object (.write tmp ⟨⟨g.dst,load g.index⟩,failWrite⟩ g.width (ObjectC.stage shape) (ObjectC.block shape).moves inc)) store
  advance : Reaches c (.assign g.index (.binary .add (load g.index) (.literal .u64 1)) back) inc
  again : Reaches c (g.branch start) back
  done : Reaches c (.ret true) g.finish

inductive Site (label header : String) : Option Block → Option Block → Prop where
  | same (b) : Site label header b b
  | jump : Site label header (some (.jump label)) (some (.jump header))
  | assign (p e) : Site label header (some (.assign p e label)) (some (.assign p e header))

structure Pair (h c : Code) where
  label : String
  gate : Gate
  parsed : readGate h.worker = some (label,gate)
  signed : h.signed = c.signed
  params : h.worker.params = c.worker.params
  locals : h.worker.locals = c.worker.locals
  entry : h.worker.entry = c.worker.entry
  cold : c.fetch label = none
  absent : h.fetch label = none
  site : ∀ l, l ≠ label → Site label gate.header (h.fetch l) (c.fetch l)
  cycle : Cycle c gate
  done : Reaches h (.ret true) gate.finish

theorem Pair.vars (p : Pair h c) : h.worker.vars = c.worker.vars := by
  rw [Scalar.Worker.vars,Scalar.Worker.vars,p.params,p.locals]

end Vive.C.Objects.Bulk
