-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Solver
import Vive.Core.CallFrame.Edges
import Vive.Core.StoredWord.Transfer

/-! Propagate inclusive unsigned bounds through the checked CFG. Both indexed
    reads and narrow stores can use what every incoming path proves. -/
namespace Vive.Core.StoredWord

private def widen (code : Nat) : Option Nat :=
  let raised := encode (loopBound (code - 1))
  if raised == code then none else some raised

/-- Move a growing unit cursor toward the next comparison threshold.
    An inclusive test against n can feed n+1 to the header. A second
    write or a register test keeps the ordinary widening. -/
private def widenCursor (p : CheckedProc) (pc dst : Nat) (old incoming : Frame) : Frame := Id.run do
  let some (.step (.cmp .lt (.reg i) limit) ..) := p.code[dst]? | return incoming
  let latch := if p.code[pc]? matches some (.jump _) then pc-1 else pc
  let some (.step (.bin .add j (.reg k) (.lit 1)) ..) := p.code[latch]? | return incoming
  if i != j || i != k then return incoming
  let next := incoming.upper (.reg i)
  let mut cap := incoming.upper limit
  if next ≤ old.upper (.reg i) || cap ≤ next then return incoming
  for site in [dst+1:latch] do
    match p.code[site]! with
    | .step (.cmp _ (.reg slot) (.lit n)) .. | .step (.cmp _ (.lit n) (.reg slot)) .. =>
      if slot == i && next ≤ n.toNat+1 then cap := min cap n.toNat
    | .step (.cmp _ a b) .. => if a == .reg i || b == .reg i then return incoming
    | .step op .. => if (Range.writtenSlots true op).any (·.contains i) then return incoming
    | _ => pure ()
  return if next < cap then incoming.put i (encode cap) else incoming

/-- A state reached by a sole forward edge replaces the previous value of
    that edge. Alternative predecessors must join, and backedges can widen. -/
def merge (p : CheckedProc) (inputs : Array Nat) (pc dst : Nat) (old incoming : Frame) :=
  if dst ≤ pc then Frame.merge widen old (widenCursor p pc dst old incoming)
  else if inputs[dst]? == some 1 then incoming else Frame.join old incoming

private def inputs (code : Array Instr) : Array Nat := Id.run do
  let mut counts := Array.replicate code.size 0
  for ins in code do
    for (dst,_) in CallFrame.outcomes (some ins) () (fun _ _ => ()) do
      counts := counts.modify dst (·+1)
  return counts

def edges (p : CheckedProc) (pc : Nat) (facts : Frame) :=
  CallFrame.outcomes p.code[pc]? facts (transfer facts)

abbrev Flow := Nat → Frame → List (Nat × Frame)

structure Certificate (p : CheckedProc) (step : Flow := edges p) where
  table : Array (Option Frame)
  closed : Analysis.closed (entry p) Frame.join step table = true

/-- Widen growing bounds while solving. Check the result against each
    ordinary edge independently of the worklist's merge policy. -/
def solve (p : CheckedProc) (step : Flow) : Option (Certificate p step) := do
  -- A sole forward edge returns the incoming frame. Frame.merge checks
  -- equality itself. Compare the resulting frame only once.
  let counts := inputs p.code
  let update := fun pc dst old incoming => Analysis.changed? old (merge p counts pc dst old incoming)
  let table ← (Analysis.iterateChanges p.code.size (entry p) update step).2
  if h : Analysis.closed (entry p) Frame.join step table then some ⟨table,h⟩ else none

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.bound? (plan : Plan p) (pc slot : Nat) : Option Nat :=
  plan.bind fun c => (c.table[pc]?).join.bind (fun facts => (facts.get? slot).map decode)

def Plan.upper? (plan : Plan p) (pc : Nat) : Arg → Option Nat
  | .lit k => some k.toNat
  | .reg i => plan.bound? pc i

/-- Query the same edge-sensitive certificate used for narrow stores. A register
    has no positive lower bound in this domain; an immediate is exact. -/
def Plan.comparison? (plan : Plan p) (pc : Nat) (cmp : Cmp) (x y : Arg) : Option Bool := do
  let hi := fun a => (plan.upper? pc a).map ceiling
  cmp.onIntervals (minimum x) (← hi x) (minimum y) (← hi y)

def Plan.admits (plan : Plan p) (pc : Nat) (arg : Arg) (layout : ByteLayout) : Bool :=
  match arg with
  | .reg slot => (plan.bound? pc slot).any (· ≤ layout.maxValue.toNat)
  | _ => false

/-- Visit each instruction once, even inside nested loops. At a loop
    header we need the next load indexed by a slot other than its cursor,
    and the next bound or scaling of that cursor. For loads it suffices to remember
    the nearest index and the first load with a different index. -/
private def needed (p : CheckedProc) : Bool := Id.run do
  let size := p.code.size
  let mut shifted := false
  let mut narrow := false
  let mut index := 0
  let mut load := size
  let mut other := size
  let mut scale : Array Nat := #[]
  for offset in [:size] do
    let pc := size - 1 - offset
    let instr := p.code[pc]?
    match instr with
    | some (.step (.byteStore _ _ (.reg _) layout) ..) =>
      if layout.bytes < 8 then return true
    | some (.step (.byteLoad _ _ atIndex layout) ..) =>
      if layout.bytes ≤ 4 then narrow := true
      if let .reg i := atIndex then
        if index != i then other := load
        index := i
        load := pc
    | some (.step (.bin .shr ..) ..) => shifted := true
    | some (.step (.cmp .le (.reg i) (.lit _)) ..)
    | some (.step (.bin .mulHi _ (.reg i) (.lit _)) ..)
    | some (.step (.bin .mulHi _ (.lit _) (.reg i)) ..) =>
      -- A unit increment needs no scaling bound under a strict header.
      if let some (.step (.cmp .le _ (.lit n)) ..) := instr then
        if (UInt64.size-2).toUInt64 ≤ n then continue
      if scale.isEmpty then scale := Array.replicate p.decl.slotCount size
      scale := scale.set! i pc
    | some (.step (.cmp .lt (.reg i) _) first finish) =>
      if first == pc+1 && pc+3 < finish then
        let last := finish-1
        if let some (.jump back) := p.code[last]? then
          let table := if index == i then other else load
          if back == pc && (table < last || (scale[i]?.getD size) < last) then return true
    | _ => pure ()
  return shifted && narrow

def analyze (p : CheckedProc) (inspectAll := false) : Plan p := do
  guard (inspectAll || needed p)
  solve p (edges p)

/-- Word bounds for a pass that can use the retained positions of calls.
    All other edges use the ordinary transfer. -/
def heldEdges (writes : String → List Nat → List Nat) (p : CheckedProc) (pc : Nat)
    (facts : Frame) : List (Nat × Frame) :=
  match p.code[pc]? with
  | some (.step (.call name _ args _) yes no) =>
    let next := forget facts (writes name args)
    [(yes,next),(no,next)]
  | _ => edges p pc facts

def retainedBounds (writes : String → List Nat → List Nat) (p : CheckedProc) :=
  (solve p (heldEdges writes p)).map (·.table)

end Vive.Core.StoredWord
