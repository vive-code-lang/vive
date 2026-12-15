-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LoopLanes.Operands

namespace Vive.Core.Native.SignedLanes

open Loops.Lanes
open LoopLanes (Bindings)
open LoopLanes.Bindings (fitsShift32 shiftCap)

-- A single-use tree of this depth adds at most 15 binary operations to one C expression.
private def expressionDepth := 4

/-- Only the low 32 bits reach a narrow choice or mask. Wrapping arithmetic and
    bitwise operations need only those bits of their inputs. A logical
    right shift can bring higher bits down, so require a bounded input.
    Leave shared nodes, reads and floating operations at their definitions. -/
private def lowExpr (s : Bindings p) (cap : Value → Nat) (uses : Thunk (Array Nat))
    (eligible : Nat → Bool) (depth : Nat) (keep : Bool) (v : Value) : StateM (Array Bool) (Option String) := do
  let depth + 1 := depth | return none
  let .term i := v | return none
  let .binary op a b := s.plan.body.terms[i]! | return none
  unless eligible i do return none
  let allowed : Bool := match op with
    | .shl => shiftCap cap b < 32
    | .shr => fitsShift32 cap a b
    | _ => LowWord.modular op
  unless allowed do return none
  -- If an ancestor remains live at full width, it still needs these inputs.
  let keep := keep || uses.get[i]! > 1
  unless keep do modify (·.set! i false)
  let x ← lowExpr s cap uses eligible depth keep a
  let y ← lowExpr s cap uses eligible depth keep b
  return some ("(" ++ C.binary op (x.getD (s.low a)) (y.getD (s.low b)) ++ ")")

/-- Compare at the compute width only when both full operands fit. -/
private def choice (s : Bindings p) (cap : Value → Nat) (uses : Thunk (Array Nat))
    (eager : Bool) (t : Test) (a b : Value) : StateM (Array Bool) (Option String) := do
  let expr := lowExpr s cap uses (fun i => uses.get[i]! == 1) expressionDepth false
  let x ← expr a
  let y ← expr b
  if x.isNone && y.isNone then return none
  let bounds := s.plan.wordBounds.get
  let fits : Value → Bool := fun v => StoredWord.argBound bounds (v.boundArg bounds) < UInt32.size
  let pred ← if fits t.left && fits t.right then do
    let l ← expr t.left
    let r ← expr t.right
    let cmp := C.compare t.cmp (l.getD (s.low t.left)) (r.getD (s.low t.right))
    pure ((if t.takeTrue then "(" else "!(") ++ cmp ++ ")")
  else pure (s.test bounds t)
  let yes := x.getD (s.low a)
  let no := y.getD (s.low b)
  return some (if eager then s!"vv_select({pred}, {yes}, {no})" else s!"{pred} ? {yes} : {no}")

/-- A choice can compute its low word when it fits, or at a mask that
    supplies its only use. Resolve choices before expanding mask inputs. -/
def projections (s : Bindings p) (cap : Value → Nat) (used : Array Bool)
    (writes : Array (Nat × Value)) : Array Bool × Array (Option String) := Id.run do
  let plan := s.plan
  let terms := plan.body.terms
  let count := fun (ns : Array Nat) v => match v with
    | Value.term i => ns.set! i (ns[i]! + 1) | _ => ns
  -- A publication adds a use to any producer reached from another term.
  let perLap := deferredIndex fun _ =>
    let roots := plan.body.rootTerms plan.body.tests plan.reductions #[]
    terms.foldl (fun ns t => t.operands.foldl count ns) (roots.map Bool.toNat)
  let counts := if writes.isEmpty then perLap else
    deferredIndex fun _ => writes.foldl (fun ns w => count ns w.2) perLap.get
  let small : Value → Bool := fun v => cap v < UInt32.size
  let mut masks := #[]
  let mut live := used
  let mut folded := Array.replicate used.size none
  for h : i in [:terms.size] do
    unless used[i]! do continue
    let mut source := i
    match terms[i] with
    | .select .. => unless small (.term i) do continue
    | .binary .band a b =>
      let left := small a
      if left == small b then continue
      let (.term k,mask) := if left then (b,a) else (a,b) | continue
      if terms[k]! matches .binary .. then
        masks := masks.push (i,k,mask)
        continue
      unless terms[k]! matches .select .. do continue
      unless counts.get[k]! == 1 do continue
      source := k
    | _ => continue
    let .select t a b := terms[source]! | continue
    -- At a mask, evaluate both truncated arms outside the branch.
    let (expr,rest) := (choice s cap counts (source != i) t a b).run live
    live := rest
    folded := folded.set! source expr
  if masks.isEmpty then return (live,folded)
  -- Direct maps preserve full writebacks separately. Keep arithmetic wide
  -- throughout a chain shared by multiple observers within each lap.
  let users := if plan.fittedMap then perLap.get else counts.get
  let shared := terms.foldl (fun (flags : Array Bool) term =>
    let i := flags.size
    flags.push (!small (.term i) && (users[i]! > 1 || term.operands.any fun v =>
      match v with | .term j => flags[j]! | _ => false))) (Array.emptyWithCapacity used.size)
  for (i,k,m) in masks do
    unless live[i]! do continue
    let eligible := fun j => !shared[j]! && folded[j]!.isNone && !small (.term j)
    let (result,rest) := (lowExpr s cap counts eligible expressionDepth false (.term k)).run live
    if let some expr := result then
      live := rest
      folded := folded.set! i (some (C.binary .band expr (s.low m)))
  return (live,folded)

end Vive.Core.Native.SignedLanes
