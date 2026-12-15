-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneAccess
import Vive.IEEE.Truncation

/-! Operand captures and conversion guards shared by scalar and packed groups. -/
namespace Vive.Core.Native

open Loops.Lanes

/-- Frame slots and writebacks for one selected loop. Scalar, packed and
    prefix groups all use the same bindings, including during replay. -/
structure LaneFrame (p : CheckedProc) where
  plan : Plan p
  writes : Array (Nat × Value)
  arg : Arg → String
  place : Nat → String
  namePrefix : String
  imageEntry? : ImageSource → Nat → String → Option String
  slots : Array Slot
  storedWords : StoredWord.Plan p
  admittedByteLoans : Bool

def LaneFrame.base (frame : LaneFrame p) (i : Nat) := frame.place i ++ ".data"

def LaneFrame.extent (frame : LaneFrame p) (i : Nat) := s!"(uint64_t){frame.place i}.len"

def LaneFrame.separationTests (frame : LaneFrame p) (count := "lane_count") :=
  frame.plan.cSeparationTests count frame.place frame.arg frame.admittedByteLoans

/-- Advance all stream cursors by the number of committed laps. -/
def LaneFrame.advance (frame : LaneFrame p) (lines : Array String) (count : String)
    (indent := "      ") : Array String :=
  frame.plan.cursors.foldl (fun acc i => acc.push s!"{indent}{frame.place i} += {count};") lines

structure LaneInputs where
  lines : Array String
  source : Nat → String
  word : Arg → String

namespace LaneInputs

/-- A mask retaining the loaded word or either half still depends on the captured address.
    Derive the projections from the read width so a shift to zero cannot qualify. -/
private def inputView? (plan : Plan p) (operand : Term) : Option Nat := do
  let read : Term → Option (Nat × ByteLayout)
    | .read s => some (s.view, s.layout)
    | .gather i layout _ => some (i, layout)
    | _ => none
  let .binary op (.term i) (.literal n) := operand | return (← read operand).1
  -- Matching shifts sign-extend a complete small cell while retaining
  -- all bits of the captured load.
  if op matches .ashr .u32 then
    if let .binary .shl (.term j) (.literal k) := plan.body.terms[i]! then
      let (view, layout) ← read plan.body.terms[j]!
      guard (k == n && n.toNat + 8 * layout.bytes == 32)
      return view
  let (view, layout) ← read plan.body.terms[i]!
  let half := (4 * layout.bytes).toUInt64
  match op with
  | .band => guard (n == layout.maxValue || n == layout.maxValue >>> half)
  | .shr => guard (n == half)
  | .ashr w => guard (n == 0 && 8 * layout.bytes == w.bits)
  | _ => none
  return view

/-- A direct read depends on this group's base pointer, and an earlier
    FP result already depends on its controls. Integer expressions can
    fold back to constants even if their sources vary between groups. -/
def needsMix (plan : Plan p) : Value → Bool
  | .term i =>
    let producer := plan.body.terms[i]!
    !producer.changesFPStatus && (inputView? plan producer).isNone
  | _ => false

/-- Bind stable byte-view bases on entry. Floating operations also capture
    their input values under the current environment. All indexed reads
    stay inside the admitted lane. -/
def bind (frame : LaneFrame p) (env : String) (share : Bool) (bindBases := false) : LaneInputs := Id.run do
  let plan := frame.plan
  let arg := frame.arg
  let address := frame.base
  let pointer := fun i =>
    if plan.body.stores.any (fun s => s.fields.any (·.1.view == i)) then "uint8_t *const"
    else "const uint8_t *const"
  unless plan.body.terms.any Term.changesFPStatus do
    unless bindBases do return ⟨#[],address,arg⟩
    let mut lines := #[]
    let mut names : Std.HashMap Nat String := {}
    for span in plan.body.requiredSpans do
      let i := span.view
      if names.contains i then continue
      let name := s!"lane_base{i}"
      names := names.insert i name
      lines := lines.push s!"    {pointer i} {name} = {address i};"
    return ⟨lines,fun i => names.getD i (address i),arg⟩
  let key := if share then "worker_env" else "vv_ieee_group()"
  let mut lines := #[s!"      const uint64_t {env} = {key};"]
  let mut captures : Std.HashMap String String := {}
  let view := fun i => (pointer i, "VV_IEEE_CAPTURE", address i)
  let value := fun (v : Value) =>
    let ty := if plan.wordCap v < UInt32.size then "const uint32_t" else "const uint64_t"
    match v with
    | .literal n => some (ty,"VV_IEEE_CAPTURE",arg (.lit n))
    | .input i =>
      match frame.slots[i]!.ty with
      | .fp precision => some (s!"const uint{precision.width}_t",s!"VV_IEEE_CAPTURE{precision.width}",arg (.reg i))
      | _ => some (ty,"VV_IEEE_CAPTURE",arg (.reg i))
    | .term k => (inputView? plan plan.body.terms[k]!).map view
  for node in plan.body.terms do
    unless node.changesFPStatus do continue
    for operand in node.operands do
      let some (ty,capture,source) := value operand | continue
      unless captures.contains source do
        let name := s!"{env}{captures.size}"
        captures := captures.insert source name
        lines := lines.push s!"      {ty} {name} = {capture}({env}, {source});"
  let read := fun x => captures.getD x x
  return ⟨lines, read ∘ address, read ∘ arg⟩

/-- Test the raw encoding before casting. Values above the common
    signed word range and negative fractions outside an unsigned guard
    replay in the checked leaf. -/
def validTrunc (p : IEEE.Precision) (kind : IEEE.Ambient.IntKind) (x : String) : String :=
  let literal := fun (v : Nat) => s!"UINT{p.width}_C({v})"
  let limit := p.integerLimit (min kind.power 63)
  if !kind.signed then s!"({x} < {literal limit})" else
    let sign := 2^(p.width-1)
    s!"((({x} & {literal (sign-1)}) < {literal limit}) | ({x} == {literal (sign+limit)}))"

end LaneInputs
end Vive.Core.Native
