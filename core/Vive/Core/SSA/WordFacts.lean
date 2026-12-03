-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.Comparison
import Vive.Core.ByteLayout

namespace Vive.Core.SSA.WordFacts

abbrev Mask := UInt64
private def all : Mask := 0xffffffffffffffff

/-- Every lower bit can carry into the highest observed output bit. -/
def through (mask : Mask) : Mask :=
  let a := mask ||| (mask >>> 1)
  let b := a ||| (a >>> 2)
  let c := b ||| (b >>> 4)
  let d := c ||| (c >>> 8)
  let e := d ||| (d >>> 16)
  e ||| (e >>> 32)

structure Known where
  low : UInt64 := 0
  high : UInt64 := 0xffffffffffffffff
  zeros : Mask := 0
  ones : Mask := 0
  deriving Inhabited, DecidableEq

def literal (n : UInt64) : Known := ⟨n,n,~~~n,n⟩
def interval (low high : UInt64) : Known := ⟨low,high,~~~(through high),0⟩
def bitwise (zeros ones : Mask) : Known := ⟨ones,~~~zeros,zeros,ones⟩

def Known.join (a b : Known) : Known :=
  ⟨min a.low b.low,max a.high b.high,a.zeros &&& b.zeros,a.ones &&& b.ones⟩

def binKnown (op : Bin) (a b : Known) : Known :=
  if a.low == a.high && b.low == b.high then literal (op.eval a.low b.low) else match op with
  | .band => bitwise (a.zeros ||| b.zeros) (a.ones &&& b.ones)
  | .bor => bitwise (a.zeros &&& b.zeros) (a.ones ||| b.ones)
  | .xor => bitwise ((a.zeros &&& b.zeros) ||| (a.ones &&& b.ones))
                    ((a.zeros &&& b.ones) ||| (a.ones &&& b.zeros))
  | .add => if a.high ≤ all - b.high then interval (a.low+b.low) (a.high+b.high) else {}
  | .sub => if b.high ≤ a.low then interval (a.low-b.high) (a.high-b.low) else {}
  | .mul => if a.high.toNat*b.high.toNat < UInt64.size then interval (a.low*b.low) (a.high*b.high) else {}
  | .mulHi => interval (IR.Bin.eval .mulHi a.low b.low) (IR.Bin.eval .mulHi a.high b.high)
  | .shl => if b.high < 64 && a.high ≤ all >>> b.high then interval (a.low <<< b.low) (a.high <<< b.high) else {}
  | .shr => if b.high < 64 then interval (a.low >>> b.high) (a.high >>> b.low) else {}
  | _ => {}

def divKnown (quot : Bool) (a b : Known) : Known :=
  if b.high == 0 then {} else
  if quot then interval (a.low / b.high) (a.high / max b.low 1)
  else interval 0 (min a.high (b.high - 1))

def Known.refine (base : Known) (relation : IR.WordRelation) (n : UInt64) : Known := Id.run do
  let low := max base.low.toNat (relation.lowerBound n.toNat)
  let high := min base.high.toNat (relation.upperBound n.toNat)
  if high < low then return base
  if low == high then return literal low.toUInt64
  return {base with
    low := low.toUInt64, high := high.toUInt64
    zeros := base.zeros ||| ~~~(through high.toUInt64)}

def compare? (c : Cmp) (a b : Known) : Option Bool :=
  c.onIntervals a.low a.high b.low b.high

structure Context where
  p : CheckedProc
  formals : Array (Option UInt64)
  params : Std.HashMap SSA.Value SSA.Parameter
  incoming : Thunk (Array (Option Edge))

abbrev Cache := Std.HashMap SSA.Value Known

/-- Only the selected edge carries this predicate. Cache definitions before
    refinement so a sibling edge never inherits it. -/
def onEdge (p : CheckedProc) (edge : Edge) (value : Value) (base : Known) : Known := Id.run do
  let .from pc exit := edge | return base
  let .step (.cmp cmp a b) .. := p.graph.sites[pc]!.instruction | return base
  let relation := cmp.edge (exit == .success)
  let some (relation,n) := (match a,b with
    | .use x,.literal k => if x == value then some (relation,k) else none
    | .literal k,.use x => if x == value then some (relation.flip,k) else none
    | _,_ => none) | return base
  return base.refine relation n

/-- A comparison entering a straight-line block also constrains any
    forwarded value on the way out. A definition in that block is a fresh
    dynamic value, even if a backedge compared its previous instance. -/
private def atSite (c : Context) (pc : Nat) (v : Value) (base : Known) : Known := Id.run do
  let head := c.p.graph.heads[pc]!
  match v with
  | .param defPC _ | .result defPC .. => if c.p.graph.heads[defPC]! == head then return base
  | _ => pure ()
  let some edge := c.incoming.get[head]! | return base
  return onEdge c.p edge v base

private partial def known (c : Context) (v : SSA.Value) : StateM Cache Known := do
  match v with
  | .literal n => return literal n
  | .input i => return (c.formals[i]?.join.map literal).getD {}
  | _ => pure ()
  if let some result := (← get)[v]? then return result
  -- Recurrences initially have the full range. Intersecting their consumers'
  -- bit demands is still useful even when their forward bounds stay unknown.
  modify (·.insert v {})
  let read := fun (w : SSA.Word) => match w with
    | .literal n => pure (literal n) | .use src => known c src | .load _ => pure {}
  let compute : StateM Cache Known := do
    match v with
    | .param .. =>
      let some p := c.params[v]? | return {}
      let mut found : Option Known := none
      for (edge,src) in p.incoming do
        let r ← known c src
        let r := match edge with
          | .entry => r
          | .from pc _ => onEdge c.p edge src (atSite c pc src r)
        found := some (found.elim r (·.join r))
      return found.getD {}
    | .result pc dst true =>
      let .step op .. := c.p.graph.sites[pc]!.instruction | return {}
      match op with
      | .set _ x => read x
      | .scalar _ (.wordOfOctet _) => return interval 0 255
      | .divmod q _ x y =>
        let a ← read x
        let b ← read y
        return divKnown (dst == q.home) a b
      | .bin f _ x y => return binKnown f (← read x) (← read y)
      | .select f _ a b x y =>
        match compare? f (← read a) (← read b) with
        | some yes => read (if yes then x else y)
        | none => return (← read x).join (← read y)
      | .byteLoad _ _ _ l | .octetLoad _ _ _ l => return interval 0 l.maxValue
      | _ => return {}
    | _ => return {}
  let result ← compute
  modify (·.insert v result)
  return result

def wordFacts (c : Context) : SSA.Word → StateM Cache Known
  | .literal n => pure (literal n) | .use v => known c v | .load _ => pure {}

/-- The checked word forms are ordinary comparisons. Keep their algebra
    here so static analysis and guarded versions ask the same question. -/
structure Fits where
  op : Bin
  left : Word
  right : Word
  result : Value

private def same (x y : Word) := x.value?.isSome && x.value? == y.value?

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
    guard (!product && (same a x || same a y))
    return ⟨.add,x,y,dst⟩
  | _ => none

def comparisonAt (c : Context) (pc : Nat) (cmp : Cmp) (a b : SSA.Word) : StateM Cache (Option Bool) := do
  let read := fun w => do
    let bounds ← wordFacts c w
    return match w with | .use v => atSite c pc v bounds | _ => bounds
  if let some answer := compare? cmp (← read a) (← read b) then return some answer
  if let some fit := noWrap? c.p cmp a b then
    if fit.op matches .add then
      let x ← wordFacts c fit.left
      let y ← wordFacts c fit.right
      if fit.admits x y then return some true
  return none

/-- Facts for the value in a physical formal at this checked program point. -/
def slotAt (c : Context) (pc slot : Nat) : StateM Cache Known := do
  let some v := c.p.graph.valueAt? pc slot | return {}
  return atSite c pc v (← wordFacts c (.use v))

private def incomingGuards (p : CheckedProc) : Array (Option Edge) := Id.run do
  let mut seen := Array.replicate p.code.size false
  let mut edges := Array.replicate p.code.size none
  if !seen.isEmpty then seen := seen.set! 0 true
  for h : pc in [:p.code.size] do
    for (dst,exit) in SSA.successors p.code[pc] do
      if p.graph.heads[dst]! != dst then continue
      if seen[dst]! then edges := edges.set! dst none
      else
        seen := seen.set! dst true
        if p.code[pc] matches .step (.cmp ..) .. then edges := edges.set! dst (some (.from pc exit))
  return edges

def contextOf (p : CheckedProc) (formals : Array (Option UInt64)) : Context :=
  ⟨p,formals,Std.HashMap.ofList (p.graph.parameters.toList.map fun a => (a.value,a)),Thunk.mk (fun _ => incomingGuards p)⟩

/-- Only provable comparisons occupy the result. All queries in a worker
    use the same procedure-local definition cache. -/
def decisions (c : Context) : StateM Cache (Std.HashMap Nat Bool) := do
  let mut found := {}
  for h : pc in [:c.p.graph.sites.size] do
    let .step (.cmp cmp a b) .. := c.p.graph.sites[pc].instruction | continue
    if let some take ← comparisonAt c pc cmp a b then
      found := found.insert pc take
  return found

end Vive.Core.SSA.WordFacts
