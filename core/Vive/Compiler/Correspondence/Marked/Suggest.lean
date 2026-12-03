-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WrittenSlots
import Vive.Compiler.Correspondence.Marked.Snapshot
import Vive.Compiler.Correspondence.Marked.Retention

/-! Propose locations for recurrent lexical bindings according to the
present symbolic values, assignments in the source body and possible
writes in the target interval. The validator independently checks the
proposal, including its fixed values and limits, on each arrival. -/
namespace Vive.Compiler.Correspondence.Marked
open Core

private def enters (pc : Nat) : Instr → Bool
  | .jump target => target == pc
  | .step _ y n => y == pc || n == pc
  | _ => false

def lastEdge (q : CheckedProc) (pc : Nat) : Option Nat := Id.run do
  let mut last := none
  for (instr,i) in q.code.zipIdx do
    if i ≥ pc && enters pc instr then last := some i
  return last

/-- A call that exits the loop may take a constant-pool slot which
survives every backedge. Follow predecessors of the header so only
writes on a recurrent path need to invalidate such a proposal. -/
private def repeated (q : CheckedProc) (pc last : Nat) : Std.HashSet Nat := Id.run do
  let mut prior := Array.replicate q.code.size ([] : List Nat)
  for i in [pc:last+1] do
    let next := match q.code[i]? with
      | some (.jump n) => [n]
      | some (.step _ y n) => [y,n]
      | _ => []
    for n in next do
      prior := prior.set! n (i :: prior[n]!)
  let mut seen : Std.HashSet Nat := {pc}
  let mut queue := [pc]
  for _ in [0:q.code.size] do
    let i :: rest := queue | break
    queue := rest
    for j in prior[i]! do
      unless seen.contains j do
        seen := seen.insert j
        queue := j :: queue
  return seen

private def changed (scope : Scope) (q : CheckedProc) (region : List Nat) (regs : Registers := #[]) : Std.HashSet Nat := Id.run do
  let slots := q.decl.slots.toArray
  let mut result := {}
  for i in region do
    let some (.step op ..) := q.code[i]? | continue
    let written := match op with
      | .set i (.lit w) => if regs[i]? = some (Atom.literal w) then [] else [i]
      | .borrow dst .. => [dst]
      | .move src dst => [src,dst]
      | .call name _ args _ => args.zipIdx.filterMap fun (i,k) => do
        guard (!(slots[i]?).any (fun (slot : Slot) => slot.ty matches .host _) && !scope.retains name args.length k)
        return i
      | _ => (Range.writtenSlots true op).getD []
    result := written.foldl (fun acc k => acc.insert k) result
  return result

private def fixed (regs : Registers) (keep : Nat → Bool) (xs : List Atom) : List (Nat × Placement) := Id.run do
  let mut places := []
  let mut origins := []
  for (v,i) in regs.zipIdx do
    if !keep i || !xs.contains v then continue
    if let .literal w := v then
      places := (i,Placement.constant w) :: places
    else if let some home := origins.lookup v then
      places := (i,.home home) :: places
    else origins := (v,i) :: origins
  return places

private def positions (regs : Registers) (keep : Nat → Bool) (xs : SavedInputs)
    (aliases : List (Nat × Placement)) : Result (List Placement) := do
  let mut used := []
  let mut slots := []
  let indices := (List.range regs.size).reverse
  for (v,moves) in xs.values.zip xs.moving do
    if !moves then
      if let .literal w := v then
        slots := Placement.constant w :: slots
        continue
    let matches_ := indices.filter (fun i => decide (regs[i]! = v))
    let group := matches_.filter (fun i => keep i != moves)
    let possible := if group.isEmpty then matches_ else group
    let preferred := match v with
      | .input i => if possible.contains i then some i else none
      | _ => none
    let fresh := possible.find? (fun i => !used.contains i)
    if let some i := preferred <|> fresh <|> possible.head? then
      slots := (aliases.lookup i).getD (.home i) :: slots
      used := i :: used
    else if let .literal w := v then slots := .constant w :: slots
    else throw "missing a carried lexical value"
  return slots.reverse

/-- The homes into which the stored provider replies open must be
vacant at the start of each round. Locally constructed alternatives
carry their own known fields throughout the phase. -/
def emptyFields (q : CheckedProc) : List Nat := Id.run do
  let mut injected : Std.HashSet Nat := {}
  for ins in q.code do
    if let .step (.inject dst ..) .. := ins then injected := injected.insert dst
  let mut slots := []
  for ins in q.code do
    if let .step (.caseOf src _ fields false) .. := ins then
      unless injected.contains src do slots := fields ++ slots
  return slots.eraseDups

def suggest (q : CheckedProc) (pc last : Nat) (regs : Registers) (facts : Facts) (xs : SavedInputs)
    (scope : Scope := none) :
    Result (Snapshot × List Placement) := do
  let updates := changed scope q (List.range' pc (last+1-pc))
  let back := (repeated q pc last).toList
  let touched := changed scope q back
  let taken := changed scope q back regs
  -- A Result tag can change on a break while remaining a fixed
  -- literal on every backedge. Prefer genuinely varying slots
  -- for its payload and other mutable bindings initialized to zero.
  let keep := fun i => !updates.contains i || (touched.contains i && !taken.contains i)
  let shared := fixed regs keep xs.values
  let ps ← positions regs keep xs shared
  let limits := Limits.propose regs facts ps
  let pool := regs.zipIdx.toList.filterMap fun (v,i) => do
    let .literal w := v | none
    guard (!taken.contains i && !ps.contains (.home i) && (shared.lookup i).isNone)
    return (i,Placement.constant w)
  let empty := (emptyFields q).filter (fun i => decide (regs[i]! = .vacant))
  return (⟨limits,shared ++ pool,empty⟩, ps)

end Vive.Compiler.Correspondence.Marked
