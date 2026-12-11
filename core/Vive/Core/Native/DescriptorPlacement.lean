-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FormalPlan
import Vive.Core.Optimize.CallPlacement
import Vive.Core.Optimize.ContextCalls.Index
import Vive.Core.Optimize.CallIndex
import Std.Data.HashMap.AdditionalOperations

/-! Choose the private calling convention after using the retained
    descriptor facts to optimize the graph. A lazy cell borrow can use
    the caller's existing slice address through a chain of forwarders. -/
namespace Vive.Core.Native.DescriptorPlacement
open FormalPlan (Edge)

private inductive Role
  | address | pending | forward | borrow | other
  deriving BEq, Inhabited

private def note (op : Op) (roles : Array Role) (i : Nat) :=
  match roles[i]? with
  | some .pending =>
    let next := match op with
      | .borrowCell _ src _ => if src == i then Role.borrow else .other
      | .call _ _ _ [] => .forward
      | _ => .other
    roles.set! i next
  | some .borrow | some .forward => roles.set! i .other
  | _ => roles

/-- Classify each slice input in one operand walk. A success path
    skipping all single borrows witnesses the bypass for each of them. -/
private def classify (q : CheckedProc) (retained : InputPlan) : Array Role := Id.run do
  let slice := fun (s : Slot) => s.ty matches .slice _
  unless q.decl.args.any slice do return #[]
  let mut roles := q.decl.args.toArray.map fun s => if slice s then Role.address else .other
  let eligible := !q.decl.cold && q.decl.nativeLeaf.isNone
  for i in retained.getD q.decl.name [] do
    if roles[i]! == .address then roles := roles.set! i (if eligible then .pending else .other)
  unless roles.contains .pending do return roles
  for ins in q.code do
    if let .step op .. := ins then
      roles := op.foldOperands roles (fun a _ i => note op a i) (fun a _ => a)
  if roles.contains .borrow then
    let all := roles
    let bypass := CallPlacement.reachesSuccess q fun ins => match ins with
      | .step (.borrowCell _ src _) .. => if all[src]? == some .borrow then [] else ins.successors
      | _ => ins.successors
    unless bypass do return roles.map fun role => if role == .borrow then .other else role
  return roles

private abbrev Roles := Std.HashMap String (Array Role)
private abbrev Calls := Std.HashMap String (List (String × Array Nat))

/-- Follow actuals backward from a lazy borrow. A retained forwarder has
    one use, so its edge belongs to one tree. Every branch must end at an
    existing address. Unrooted forwarding cycles are never visited. -/
private def chain? (roles : Roles) (calls : Calls) (root : Edge) : Option (List Edge) := do
  let mut chain := []
  let mut pending := [root]
  while true do
    let (name,i) :: rest := pending | break
    pending := rest
    chain := (name,i) :: chain
    let sites ← calls[name]?
    for (caller,args) in sites do
      let position ← args[i]?
      match (← roles[caller]?)[position]? with
      | some .address => continue
      | some .forward => pending := (caller,position) :: pending
      | _ => none
  return chain

private abbrev References := Std.HashMap String (Std.HashSet Nat)

private def references (g : Checked) (retained : InputPlan) : References := Id.run do
  let mut roles : Roles := {}
  let mut roots := #[]
  let mut names : Std.HashSet String := {}
  for q in g.procs do
    let args := classify q retained
    if args.isEmpty then continue
    let name := q.decl.name
    roles := roles.insert name args
    if args.contains .forward || args.contains .borrow then names := names.insert name
    for i in [:args.size] do
      if args[i]! == .borrow then roots := roots.push (name,i)
  if roots.isEmpty then return {}
  let index := ContextCalls.CallIndex.build g.procs names.contains
  let calls : Calls := index.sites.map fun _ sites =>
    sites.map fun site => (site.caller.decl.name,(site.args?.getD []).toArray.map SSA.Binding.home)
  let mut refs : References := {}
  for root in roots do
    if let some chain := chain? roles calls root then
      for (name,i) in chain do refs := refs.alter name (fun old => some ((old.getD {}).insert i))
  return refs

private def excludeSlots (retained : InputPlan) (name : String) (positions : Std.HashSet Nat) :=
  retained.insert name ((retained.getD name []).filter (!positions.contains ·))

private def byValue (retained : InputPlan) (refs : List (String × Std.HashSet Nat)) :=
  refs.foldl (fun plan (name,positions) => excludeSlots plan name positions) retained

private theorem excludeSlots_subset (selected : i ∈ (excludeSlots retained name positions).getD key []) :
    i ∈ retained.getD key [] := by
  unfold excludeSlots at selected
  by_cases h : name = key
  · subst key
    simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert_self, Option.getD_some,
      List.mem_filter] at selected
    simpa only [Std.HashMap.getD_eq_getD_getElem?] using selected.1
  · simpa [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert, h] using selected

private theorem byValue_subset (refs : List (String × Std.HashSet Nat))
    (selected : i ∈ (byValue retained refs).getD key []) : i ∈ retained.getD key [] := by
  induction refs generalizing retained with
  | nil => exact selected
  | cons item rest ih =>
    rcases item with ⟨name,positions⟩
    exact excludeSlots_subset (ih (retained := excludeSlots retained name positions) selected)

def place (g : Checked) (retained : InputPlan) := byValue retained (references g retained).toList

/-- Address selection only changes how retained descriptors are passed.
    Every by-value position still has the original retention guarantee. -/
theorem retained_input (h : i ∈ (place g retained).getD name []) :
    i ∈ retained.getD name [] := byValue_subset _ h

end Vive.Core.Native.DescriptorPlacement
