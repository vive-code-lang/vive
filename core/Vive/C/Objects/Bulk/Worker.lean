-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Fill
import Vive.C.Objects.Group.Bindings
import Vive.Core.Native.ObjectC.Command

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

/-- A cold loop can read its exclusive stop from a slot or from
    the literal that also appears in the fast body's preflight. -/
inductive Limit (vars : Machine.Vars) : Expr → Core.Arg → Prop where
  | literal (v : UInt64) : Limit vars (.literal .u64 v.toNat) (.lit v)
  | named (direct : ¬ (p matches .field ..)) (home : Machine.index vars p = some i)
      (kind : Machine.numeric vars p = some .u64) : Limit vars (load p) (.reg i)

structure Counter (c : Code) (g : Gate) where
  tmp : Place
  bound : Core.Arg
  limit : Limit c.worker.vars g.limit bound
  (cursor temp src dst : Nat)
  (start store inc back failWrite : String)
  shape : Core.ObjectShape
  printable : ObjectC.Printable shape
  plain : shape.bytePlain
  width : shape.layout.size = g.width
  positive : 0 < g.width
  indexDirect : ¬ (g.index matches .field ..)
  tempDirect : ¬ (tmp matches .field ..)
  iHome : Machine.index c.worker.vars g.index = some cursor
  tHome : Machine.index c.worker.vars tmp = some temp
  sHome : Machine.index c.worker.vars g.src = some src
  dHome : Machine.index c.worker.vars g.dst = some dst
  iWord : Machine.numeric c.worker.vars g.index = some .u64
  tKind : Machine.numeric c.worker.vars tmp = (ObjectC.stage shape).map Machine.ctype
  fresh : cursor ≠ temp ∧ bound ≠ .reg cursor ∧ cursor ≠ src ∧ cursor ≠ dst ∧ temp ≠ dst
  first : Group.lookup c g.header = some (.atom (g.branch start))
  write : Reaches c (.atom (.object (.write tmp ⟨⟨g.dst,load g.index⟩,failWrite⟩ g.width (ObjectC.stage shape) (ObjectC.block shape).moves inc))) store
  advance : Reaches c (.atom (.assign g.index (.binary .add (load g.index) (.literal .u64 1)) back)) inc
  again : Reaches c (.atom (g.branch start)) back

/-- Only staged transfers write the element slot. -/
abbrev Counter.Staged (p : Counter c g) := p.temp ≠ p.src ∧ p.bound ≠ .reg p.temp

structure Cycle (c : Code) (g : Gate) extends Counter c g where
  staged : toCounter.Staged
  copy : g.action = .copy tmp none
  failRead : String
  mode : ObjectC.LoadMode
  read : Reaches c (.atom (.object (.read tmp ⟨⟨g.src,load g.index⟩,failRead⟩ g.width (ObjectC.copies mode shape) (ObjectC.block shape).checks store))) start

structure SliceCycle (c : Code) (g : Gate) extends Counter c g where
  staged : toCounter.Staged
  ty : String
  ref : Nat
  copy : g.action = .copy tmp (some ref)
  (next failRead : String)
  storage : Storage.named ty = ObjectC.stage shape
  distinct : ref ≠ cursor ∧ bound ≠ .reg ref ∧ ref ≠ dst ∧ ref ≠ src ∧ ref ≠ temp
  refRead : Reaches c (.local_ (.sequence (.item ref ⟨⟨src,false,0,"vv_slice"⟩,none,g.width,ty⟩
    (load g.index) next failRead))) start
  read : Reaches c (.local_ (.copy temp ⟨ref,true,0,ty⟩ g.width (ObjectC.stage shape) store)) next

/-- A same-type cast can surround the scalar loaded into the staging slot. -/
def scalarSource (ty : Scalar.CType) : Expr → Option Place
  | .load (.outer p) => some p
  | .cast k e => if k == ty then scalarSource ty e else none
  | _ => none

def Counter.snapshot (p : Counter c g) (ty : String) : Prop :=
  match ObjectC.stage p.shape with
  | none => Reaches c (.local_ (.copy p.temp ⟨p.src,false,0,ty⟩ g.width none p.store)) p.start
  | some k => ∃ e, scalarSource (Machine.ctype k) e = some g.src ∧
      Reaches c (.atom (.assign p.tmp e p.store)) p.start

def Counter.paint (p : Counter c g) (seed : Seed) : Paint :=
  ⟨seed,if p.temp = p.src then none else some p.tmp,p.back,(ObjectC.block p.shape).moves⟩

structure Fill (c : Code) (g : Gate) extends Counter c g where
  ty : String
  fill : g.action = .paint (toCounter.paint (.slot ty))
  storage : Storage.named ty = ObjectC.stage shape
  seed : ObjectC.stage shape = none ∨
    (¬ (g.src matches .field ..) ∧ Machine.numeric c.worker.vars g.src = (ObjectC.stage shape).map Machine.ctype)
  read : (temp = src ∧ start = store) ∨ (toCounter.Staged ∧ toCounter.snapshot ty)

/-- A closed initializer in the original label can contain narrowing
    casts. Evaluate those casts in their written order. -/
def initializer : Expr → Option Scalar.Number
  | .literal ty n => if 0 ≤ n ∧ n ≤ ty.upper then some ⟨ty,n⟩ else none
  | .cast ty e => (initializer e).map (fun n => Scalar.converted ty n.val)
  | _ => none

structure Fixed (c : Code) (g : Gate) extends Counter c g where
  staged : toCounter.Staged
  kind : Storage
  (seed value : Scalar.Number)
  expr : Expr
  fill : g.action = .paint (toCounter.paint (.literal kind seed))
  assign : Reaches c (.atom (.assign tmp expr store)) start
  output : ObjectC.stage shape = some kind
  eval : initializer expr = some value
  cell : (Machine.ctype kind).convert value.val = (Machine.ctype kind).convert seed.val
  size : (storedBytes kind seed).size = g.width

inductive Loop (c : Code) (g : Gate)
  | copy (p : Cycle c g)
  | slice (p : SliceCycle c g)
  | fill (p : Fill c g)
  | fixed (p : Fixed c g)

def Loop.counter : Loop c g → Counter c g
  | .copy p => p.toCounter
  | .slice p => p.toCounter
  | .fill p => p.toCounter
  | .fixed p => p.toCounter

def Loop.refs : Loop c g → List Nat
  | .slice p => [p.ref]
  | _ => []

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
  parsed : readGate h = some (label,gate)
  signed : h.signed = c.signed
  params : h.worker.params = c.worker.params
  locals : h.worker.locals = c.worker.locals
  entry : h.worker.entry = c.worker.entry
  cold : Group.lookup c label = none
  site : ∀ l, l ≠ label → Site label gate.header (Group.lookup h l) (Group.lookup c l)
  plain : ∀ l, Plain (Group.lookup c l)

structure Transfer (h c : Code) extends Pair h c where
  cycle : Loop c gate

theorem Pair.vars (p : Pair h c) : h.worker.vars = c.worker.vars := by
  rw [Scalar.Worker.vars,Scalar.Worker.vars,p.params,p.locals]

end Vive.C.Objects.Bulk
