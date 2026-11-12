-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LinearByteFold.Formula
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.LinearByteFold.Loop
import Vive.Core.IR.Comparison

namespace Vive.Core.LinearByteFold
namespace Transition

/-- Indices denote cursor+offset under the fast path's span test. Only zero
    and one are needed for a byte stream. Other loop invariants remain opaque. -/
private inductive Value where
  | constant (n : UInt64)
  | index (offset : Nat)
  | extent
  | bits (a : Formula)
  deriving BEq, Inhabited

private abbrev Frame := Array (Option Value)

private def read (s : Frame) : Arg → Option Value
  | .lit n => some (.constant n)
  | .reg i => s[i]?.join

private def Value.form? : Value → Option Formula
  | .constant n => some (Formula.literal n)
  | .bits a => some a
  | _ => none

private def Value.number? : Value → Option UInt64
  | .constant n => some n
  | _ => none

private def ofForm (a : Formula) : Value :=
  if a.all (fun f => f == 0 || f == Formula.one) then .constant a.upper else .bits a

private def binary (f : Bin) (a b : Value) : Option Value := do
  match a,b with
  | .constant x,.constant y => return .constant (f.eval x y)
  | .index d,.constant 1 | .constant 1,.index d =>
    if f matches .add then guard (d == 0); return .index 1
  | .index x,.index y =>
    if f matches .sub then return .constant (x.toUInt64 - y.toUInt64)
  | _,_ => pure ()
  return ofForm (← Formula.binary? f (← a.form?) (← b.form?) b.number?)

private def upper (indexMax : UInt64) : Value → UInt64
  | .constant n => n
  | .bits a => a.upper
  | .index i => indexMax - (1 - i.toUInt64)
  | .extent => 0xffffffffffffffff

private def compare (cap : UInt64) (cmp : Cmp) (a b : Value) : Option Form := do
  let flag := fun (v : Bool) => if v then Formula.one else 0
  if a == b then return flag (cmp.eval 0 0)
  if let .index x := a then
    if let .index y := b then return flag (cmp.eval x.toUInt64 y.toUInt64)
    if b == .extent && (cmp matches .le) then return Formula.one
  let low := fun (v : Value) => v.number?.getD 0
  if let some b := cmp.onIntervals (low a) (upper cap a) (low b) (upper cap b) then return flag b
  guard (cmp matches .eq)
  Formula.equal? (← a.form?) (← b.form?)

private def merge (f : Form) (a b : Frame) : Frame :=
  a.zipWith (fun x y => if x == y then x else do
    return ofForm (← Formula.select? f (← (← x).form?) (← (← y).form?))) b

/-- A window call can stand for a byte read only if the actual callee is the
    transparent checked load, retaining the view and publishing one fresh word. -/
private def readCall (g : Checked) (view : Nat) (frame : Frame)
    (name : String) (args : List Nat) (windows : List CallWindow) : Option Nat := do
  let [src,dst] := args | none
  let [w] := windows | none
  guard (src == view && w.position == 0 && read frame w.start == some (.index 0) &&
    read frame w.count == some (.constant 1))
  let p ← g.findProc? name
  let [v,r] := p.decl.args | none
  guard (p.decl.nativeLeaf.isNone && v.ty == .bytes && p.decl.liveOnExit true v &&
    p.decl.liveOnExit false v && v.live && r.ty == .word && p.decl.isFreshSuccessResult r)
  let .step (.byteLoad 1 0 (.lit 0) .u8) yes no ← p.code[0]? | none
  guard ((p.code[yes]? matches some (.ret true)) && (p.code[no]? matches some (.ret false)))
  return dst

private structure Context where
  graph : Checked
  proc : CheckedProc
  region : Loops.Region
  view : Nat
  joins : Array Nat

private structure Work where
  fuel : Nat
  cap : UInt64 := 0xffffffffffffffff

private abbrev Walk := StateT Work Option
private def lift? (x : Option α) : Walk α := StateT.lift x

/-- Single-lap symbolic execution. Unknown words propagate through pure
    assignments, but may never decide an edge. Dynamic affine diamonds are
    followed independently; both arms must reach the latch. -/
private partial def walk (c : Context) (pc stop : Nat) (s : Frame) : Walk Frame := do
  if pc == stop then return s
  let work ← get
  guard (work.fuel > 0 && c.region.contains pc)
  set {work with fuel := work.fuel-1}
  let next := fun target frame => walk c target stop frame
  match c.proc.code[pc]! with
  | .jump dst => next dst s
  | .step op yes no =>
    let assign := fun dst val => next yes (s.set! dst val)
    match op with
    | .cmp cmp a b =>
      let x ← lift? (read s a)
      let y ← lift? (read s b)
      -- Version the lap for a bounded endpoint only if the cursor comparison
      -- would otherwise be unknown. Larger endpoints take the original loop.
      if let (.le,.index _,.constant n) := (cmp,x,y) then
        modify fun w => {w with cap := min w.cap n}
      let pred ← lift? (compare (← get).cap cmp x y)
      if pred == Formula.one then next yes s else if pred == 0 then next no s
      else
        if yes == no then return ← next yes s
        let join ← lift? c.joins[pc]?
        guard (c.region.contains join && pc != join)
        let a ← walk c yes join s
        let b ← walk c no join s
        next join (merge pred a b)
    | .bin f dst a b => assign dst (do binary f (← read s a) (← read s b))
    | .set dst a => assign dst (read s a)
    | .len dst v => guard (v == c.view); assign dst (some .extent)
    | .byteLoad dst v idx .u8 =>
      guard (v == c.view && read s idx == some (.index 0))
      assign dst (some (.bits (Formula.input 32 8)))
    | .call name [] args windows =>
      let dst ← lift? (readCall c.graph c.view s name args windows)
      assign dst (some (.bits (Formula.input 32 8)))
    | .drop dst | .clear dst =>
      guard ((c.proc.decl.slots[dst]?).any (·.ty == .word))
      assign dst none
    | _ => failure
  | _ => failure

/-- Build a one-iteration projection for reconverging diamonds. Dropping
    outgoing edges here only proposes joins: execution must still prove that
    each actual path reaches its proposed join using admissible operations. -/
private def joins? (p : CheckedProc) (inner : Loops.Region) := do
  guard (!inner.contains 0)
  let mut edges := Array.replicate p.code.size []
  edges := edges.set! 0 [inner.header]
  for pc in inner.members do
    let successors := Instr.successors p.code[pc]!
    edges := edges.set! pc (successors.filter fun dst => dst != inner.header && inner.contains dst)
  ControlFlow.acyclicJoins? edges

private def bit (i : Nat) : Nat := 1 <<< i

/-- Scalar values observed before replacement, including on refused calls.
    Loans and non-word lifetimes are never summarized as redundant scratch. -/
private def liveIn (p : CheckedProc) (readFits : Nat → Bool) : Array Nat := Id.run do
  let allSlots := (1 <<< p.decl.slots.length) - 1
  let reads := p.code.map fun ins => match ins with
    | .ret ok => p.decl.args.zipIdx.foldl (fun mask (s,i) =>
        if p.decl.liveOnExit ok s then mask ||| bit i else mask) 0
    | .step (.drop _) .. | .step (.clear _) .. => 0
    | .step (.bank _) .. | .step (.protocol _) .. | .step .joinStart .. => allSlots
    | .step op .. => op.foldOperands 0 (fun m r i => if r == .write then m else m ||| bit i)
        (fun m a => match a with | .reg i => m ||| bit i | _ => m)
    | _ => 0
  let mustWrite := p.code.map fun
    | .step op .. => op.foldOperands 0 (fun m r i => if r == .write || r == .clear || r == .take then m ||| bit i else m)
        (fun m _ => m)
    | _ => 0
  return backwardBits p.code fun pc live => Id.run do
    let after := (SSA.successors p.code[pc]!).foldl (fun m (dst,edge) =>
      let xs := live[dst]!
      if edge == .refusal && readFits pc && (p.code[pc]! matches .step (.byteLoad ..) ..) then m
      else m ||| (if edge == .success then xs ^^^ (xs &&& mustWrite[pc]!) else xs)) 0
    return reads[pc]! ||| after


private def writes? (p : CheckedProc) (region : Loops.Region) (graph : Checked) : Option (Nat × Nat) := do
  let slots := p.decl.slots.toArray
  let mut written := 0
  let mut view := none
  for pc in region.members do
    let .step op .. := p.code[pc]! | continue
    let (dst, src) ← match op with
      | .set d _ | .bin _ d .. | .len d _ | .clear d | .drop d => pure (some d,none)
      | .byteLoad d v _ .u8 => pure (some d,some v)
      | .call name [] [v,d] [_] =>
        guard ((graph.findProc? name).isSome)
        pure (some d,some v)
      | .cmp .. => pure (none,none)
      | _ => none
    if let some v := src then
      guard (view.all (· == v))
      view := some v
    if let some i := dst then
      guard ((slots[i]?).any fun slot => slot.ty == .word && slot.placeHome.isNone)
      written := written ||| bit i
  -- An addressable word can be observed through another live place.
  for ins in p.code do
    if let .step op .. := ins then
      guard (op.foldOperands true (fun ok role i => ok && !(role == .address && written.testBit i)) (fun ok _ => ok))
  return (written,← view)

structure Derived extends Loop where
  cap : UInt64

def find? (g : Checked) (p : CheckedProc) (outer inner : Loops.Region) (live : Thunk (Array Nat)) : Option Derived := do
  let .step (.cmp cmp (.reg index) bound) yes no ← p.code[outer.header]? | none
  let body ← match cmp with | .lt => some yes | .eq => some no | _ => none
  let exit := if body == yes then no else yes
  guard (outer.contains body && !outer.contains exit)
  guard (inner.members.any fun pc => p.code[pc]! matches .step (.bin .xor ..) ..)
  let (written,view) ← writes? p outer g
  guard ((p.decl.slots[view]?).any fun s => s.ty == .bytes || s.ty == .mutbytes)
  if let .reg i := bound then guard (!written.testBit i)
  let visible := live.get[outer.header]! &&& written
  let states := (List.range p.decl.slots.length).filter fun i => i != index && visible.testBit i
  let [state] := states | none
  let joins ← joins? p inner
  let context := {graph := g, proc := p, region := outer, view, joins : Context}
  let slots := Array.replicate p.decl.slots.length none
  let frame := (slots.set! state (some (.bits (Formula.input 0 32)))).set! index (some (.index 0))
  let (done,work) ← (walk context body outer.header frame).run {fuel := outer.members.size * 16}
  guard (done[index]! == some (.index 1))
  let words ← (← (← done[state]!).form?).table?
  return ⟨⟨outer.header,view,index,state,bound,.literal ⟨.u32,words⟩,some exit⟩,work.cap⟩

def liveness (p : CheckedProc) (readFits : Nat → Bool) := Thunk.mk fun _ => liveIn p readFits

end Transition
end Vive.Core.LinearByteFold
