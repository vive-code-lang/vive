-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.WordFacts.Domain

/-! Recover word predicates from the selected edge and overflow tests
    from SSA definitions. Each query shares the worker's join index. -/
namespace Vive.Core.SSA.WordFacts

/-- An incoming comparison supplies a predicate only while it is the
    block's unique incoming edge. -/
inductive Arrival where
  | unseen
  | unguarded
  | comparison (edge : Edge)
  deriving Inhabited

@[inline] def Arrival.edge? : Arrival → Option Edge
  | .comparison edge => some edge
  | _ => none

structure Context where
  p : CheckedProc
  formals : Array (Option UInt64)
  incoming : Thunk (Array Arrival)
  mayCycle : Thunk Bool

@[inline] def Context.params (c : Context) := c.p.graph.joins.get.byValue

abbrev Cache := Std.HashMap SSA.Value Known

private def incomingGuards (p : CheckedProc) : Array Arrival := Id.run do
  let mut edges := Array.replicate p.code.size Arrival.unseen
  if !edges.isEmpty then edges := edges.set! 0 .unguarded
  for h : pc in [:p.code.size] do
    let ins := p.code[pc]
    -- A window preflight reaches the ordinary refusal target of a call,
    -- which already rules out a unique comparison at that block.
    for dst in ins.successors do
      if p.graph.heads[dst]! != dst then continue
      match edges[dst]!,ins with
      | .unguarded,_ => pure ()
      | .unseen,.step (.cmp ..) yes _ =>
        edges := edges.set! dst (.comparison (.from pc (if dst == yes then .success else .refusal)))
      | _,_ => edges := edges.set! dst .unguarded
  return edges

private def hasBackwardEdge (p : CheckedProc) : Bool := Id.run do
  for h : pc in [:p.code.size] do
    match p.code[pc] with
    | .jump dst => if dst ≤ pc then return true
    | .step _ yes no => if yes ≤ pc || no ≤ pc then return true
    | _ => pure ()
  return false

def contextOf (p : CheckedProc) (formals : Array (Option UInt64)) : Context :=
  ⟨p,formals,Thunk.mk (fun _ => incomingGuards p),
    Thunk.mk (fun _ => !p.graph.parameters.isEmpty && hasBackwardEdge p)⟩

abbrev Predicate := IR.WordRelation × UInt64

@[inline] def predicate (relation : IR.WordRelation) (v : Value) (a b : Word) : Option Predicate :=
  match a,b with
  | .use x,.literal k => if x == v then some (relation,k) else none
  | .literal k,.use x => if x == v then some (relation.flip,k) else none
  | _,_ => none

@[inline] def edgePredicate (p : CheckedProc) (edge : Edge) (value : Value) : Option Predicate := do
  let .from pc exit := edge | none
  let .step (.cmp cmp a b) .. := p.graph.sites[pc]!.instruction | none
  predicate (cmp.edge (exit == .success)) value a b

@[inline] def Known.when (base : Known) (test : Option Predicate) : Known :=
  match test with
  | some (relation,n) => base.refine relation n
  | none => base

/-- Only the selected edge carries this predicate. Cache definitions before
    refinement so a sibling edge never inherits it. -/
def onEdge (p : CheckedProc) (edge : Edge) (value : Value) (base : Known) : Known :=
  base.when (edgePredicate p edge value)

/-- A comparison entering a straight-line block also constrains any
    forwarded value on the way out. A definition in that block is a fresh
    dynamic value, even if a backedge compared its previous instance. -/
@[inline] def siteEdge? (c : Context) (pc : Nat) (v : Value) : Option Edge := do
  let head := c.p.graph.heads[pc]!
  match v with
  | .param defPC _ | .result defPC .. => if c.p.graph.heads[defPC]! == head then none else pure ()
  | _ => pure ()
  if head == 0 then none else c.incoming.get[head]!.edge?

@[inline] def sitePredicate (c : Context) (pc : Nat) (v : Value) : Option Predicate := do
  edgePredicate c.p (← siteEdge? c pc v) v

def atSite (c : Context) (pc : Nat) (v : Value) (base : Known) : Known :=
  base.when (sitePredicate c pc v)

/-- The checked word forms are ordinary comparisons. Keep their algebra
    here so static analysis and guarded versions ask the same question. -/
structure Fits where
  op : Bin
  left : Word
  right : Word
  result : Value

def sameValue (x y : Word) := x.value?.isSome && x.value? == y.value?

def Fits.admits (f : Fits) (x y : Known) : Bool :=
  match f.op with
  | .mul => x.high.toNat * y.high.toNat < UInt64.size
  | .add => x.high ≤ all - y.high
  | _ => false

def noWrap? (p : CheckedProc) (cmp : Cmp) (a b : Word) : Option Fits := do
  let (dst, product) ← match cmp,a,b with
    | .eq,.use dst,.literal 0 | .eq,.literal 0,.use dst => some (dst,true)
    | .le,_,.use dst => some (dst,false)
    | _,_,_ => none
  let .result pc _ true := dst | none
  match p.graph.sites[pc]!.instruction with
  | .step (.bin .mulHi _ x y) .. =>
    guard product
    return ⟨.mul,x,y,dst⟩
  | .step (.bin .add _ x y) .. =>
    guard (!product && (sameValue a x || sameValue a y))
    return ⟨.add,x,y,dst⟩
  | _ => none

end Vive.Core.SSA.WordFacts
