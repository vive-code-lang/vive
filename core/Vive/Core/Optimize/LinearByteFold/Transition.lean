-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Joins
import Vive.Core.Optimize.LinearByteFold.Formula
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.LinearByteFold.Loop
import Vive.Core.IR.Comparison

namespace Vive.Core.LinearByteFold
namespace Transition

-- The two sides of a branch share the array in each unchanged binding.
local instance : BEq Formula :=
  ⟨fun x y => withPtrEq x y (fun _ => x == y) (by rintro rfl; simp)⟩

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
  -- Zero tests and one-bit shifts reuse these two constant arrays.
  | .constant 0 => some (Formula.literal 0)
  | .constant 1 => some (Formula.literal 1)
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
private def readCall (effects : EffectPlan) (view : Nat) (frame : Frame)
    (name : String) (args : List Nat) (windows : List CallWindow) : Option Nat := do
  let r ← effects.exactAccess? name
  let [w] := windows | none
  guard (w.position == r.view && read frame w.start == some (.index 0) &&
    read frame w.count == some (.constant 1))
  let .byteLoad dst src (.lit 0) .u8 ← r.apply args | none
  guard (src == view)
  return dst

private structure Context (p : CheckedProc) where
  effects : EffectPlan
  region : Loops.Region
  view : Nat
  joins : Nat → Nat

private structure Work where
  fuel : Nat
  cap : UInt64 := 0xffffffffffffffff

private abbrev Walk := StateT Work Option
private def lift? (x : Option α) : Walk α := StateT.lift x

/-- A nominal transfer must preserve every bit for the entire versioned lap.
    Restrict its endpoint for a narrow index. Never silently wrap a cast or
    erase an observable failure. -/
private def integer (op : IntOp) (x y : Value) : Walk Value := do
  guard (!op.src.signed && !op.dst.rep.signed)
  match op.fn with
  | .set | .bits | .cast =>
    guard (op.dst.lo == 0)
    let high := intWord op.dst.hi
    if x matches .index _ then modify fun w => {w with cap := min w.cap high}
    guard (upper (← get).cap x ≤ high)
    return x
  | .band => lift? (binary .band x y)
  | .xor => lift? (binary .xor x y)
  | .shiftR | .shr =>
    guard (op.dst.unrestricted && (← lift? y.number?).toNat < op.src.bits)
    lift? (binary .shr x y)
  | .eq =>
    let bit ← lift? (compare (← get).cap .eq x y)
    return ofForm ((Formula.literal 0).set! 0 bit)
  | _ => failure

/-- Single-lap symbolic execution. Unknown words propagate through pure
    assignments, but may never decide an edge. Dynamic affine diamonds are
    followed independently; both arms must reach the latch. -/
private partial def walk (c : Context p) (pc stop : Nat) (s : Frame) : Walk Frame := do
  if pc == stop then return s
  let work ← get
  guard (work.fuel > 0 && c.region.contains pc)
  set {work with fuel := work.fuel-1}
  let next := fun target frame => walk c target stop frame
  match p.code[pc]! with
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
        let join := c.joins pc
        guard (c.region.contains join && pc != join)
        let a ← walk c yes join s
        let b ← walk c no join s
        next join (merge pred a b)
    | .bin f dst a b => assign dst (do binary f (← read s a) (← read s b))
    | .set dst a => assign dst (read s a)
    | .scalar dst (.wordOfBool i) | .scalar dst (.copy i) => assign dst (read s (.reg i))
    | .scalar dst (.integer op a b) =>
      let v ← integer op (← lift? (read s a)) (← lift? (read s b))
      assign dst (some v)
    | .len dst v => guard (v == c.view); assign dst (some .extent)
    | .byteLoad dst v idx .u8 =>
      guard (v == c.view && read s idx == some (.index 0))
      assign dst (some (.bits (Formula.input 32 8)))
    | .call name [] args windows =>
      let dst ← lift? (readCall c.effects c.view s name args windows)
      assign dst (some (.bits (Formula.input 32 8)))
    | .drop dst | .clear dst => assign dst none
    | _ => failure
  | _ => failure

/-- Build a one-iteration projection for reconverging diamonds. Dropping
    outgoing edges here only proposes joins: execution must still prove that
    each actual path reaches its proposed join using admissible operations. -/
private def joins? (p : CheckedProc) (inner : Loops.Region) :=
  ControlFlow.acyclicJoins? p.code.size inner.header p.code.size (fun pc =>
    (Instr.successors p.code[pc]!).filter fun dst => dst != inner.header && inner.contains dst)

private def writes? (table : SlotTable p) (region : Loops.Region) (effects : EffectPlan) : Option (BitMask × Nat) := do
  let mut written : BitMask := 0
  let mut view := none
  for pc in region.members do
    let .step op .. := p.code[pc]! | continue
    let (dst, src) ← match op with
      | .set d _ | .bin _ d .. | .len d _ | .clear d | .drop d => pure (some d,none)
      | .byteLoad d v _ .u8 => pure (some d,some v)
      | .call name [] args [_] =>
        let r ← effects.exactAccess? name
        let .byteLoad d v (.lit 0) .u8 ← r.apply args | none
        pure (some d,some v)
      | .scalar d (.integer ..) | .scalar d (.wordOfBool _) | .scalar d (.copy _) => pure (some d,none)
      | .cmp .. => pure (none,none)
      | _ => none
    if let some v := src then
      guard (view.all (· == v))
      view := some v
    if let some i := dst then
      guard ((table.val[i]?).any fun slot => slot.placeHome.isNone &&
        (slot.ty == .boolean || slot.ty.intDomain?.any (!·.rep.signed)))
      written := written ||| BitMask.bit i
  -- An addressable word can be observed through another live place.
  guard (p.code.all fun ins => match ins with
    | .step op .. => op.foldOperands true (fun ok role i => ok && !(role == .address && written.contains i)) (fun ok _ => ok)
    | _ => true)
  return (written,← view)

structure Derived extends Loop where
  cap : UInt64

def find? (effects : EffectPlan) (p : CheckedProc) (outer inner : Loops.Region) (live : Thunk (Array Nat)) : Option Derived := do
  let .step (.cmp cmp (.reg index) bound) yes no ← p.code[outer.header]? | none
  let body ← match cmp with | .lt => some yes | .eq => some no | _ => none
  let exit := if body == yes then no else yes
  guard (outer.contains body && !outer.contains exit)
  guard (inner.members.any fun pc => match p.code[pc]! with
    | .step (.bin .xor ..) .. => true
    | .step (.scalar _ (.integer op ..)) .. => op.fn == .xor
    | _ => false)
  let table := p.slotTable
  let (written,view) ← writes? table outer effects
  guard ((table.val[view]?).any (·.ty.isByteView))
  if let .reg i := bound then guard (!written.contains i)
  let visible := BitMask.without (live.get[outer.header]! &&& written) (BitMask.bit index)
  -- Each written destination has a checked home. Only the state can
  -- be observable alongside the index.
  let state := visible.log2
  guard (visible == BitMask.bit state)
  let domain ← table.val[state]!.ty.intDomain?
  guard (domain.lo == 0 && domain.hi ≥ 0xffffffff)
  let joins ← joins? p inner
  let context : Context p := {effects,region := outer,view,joins}
  let slots := Array.replicate table.val.size none
  let frame := (slots.set! state (some (.bits (Formula.input 0 32)))).set! index (some (.index 0))
  let (done,work) ← (walk context body outer.header frame).run {fuel := outer.members.size * 16}
  guard (done[index]! == some (.index 1))
  let words ← (← (← done[state]!).form?).table?
  return ⟨⟨outer.header,view,index,state,bound,.literal ⟨.u32,words⟩,.complete exit⟩,work.cap⟩

def liveness (p : CheckedProc) (readFits : Nat → Bool) := Thunk.mk fun _ => SlotUse.liveBefore p readFits

end Transition
end Vive.Core.LinearByteFold
