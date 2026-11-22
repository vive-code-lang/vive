-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

inductive AccessPayload where
  | read (result : Nat)
  | write (value : Arg)
  deriving BEq, Repr, Inhabited

/-- A body equivalent on both exits to a single checked access. Byte fields
    retain their layout. A word owner is indexed in whole cells. -/
structure ExactAccess where
  view : Nat
  index : Arg
  layout : Option ByteLayout
  payload : AccessPayload
  deriving BEq, Repr, Inhabited

def ExactAccess.apply (a : ExactAccess) (slots : List Nat) : Option Op := do
  let word : Arg → Option Arg
    | .lit n => some (.lit n)
    | .reg i => (slots[i]?).map (fun j => .reg j)
  let view ← slots[a.view]?
  let index ← word a.index
  match a.payload with
  | .read result =>
    let dst ← slots[result]?
    return match a.layout with
      | some fmt => .byteLoad dst view index fmt
      | none => .load dst view index
  | .write value =>
    let src ← word value
    return match a.layout with
      | some fmt => .byteStore view index src fmt
      | none => .store view index src

private def formalWord? : SSA.Word → Option Arg
  | .literal n | .use (.literal n) => some (.lit n)
  | .use (.input i) => some (.reg i)
  | _ => none

private def access? (callee : String → Option ExactAccess) (ins : Operation SSA.Binding SSA.Word) : Option ExactAccess := do
  match ins with
  | .byteLoad dst src i fmt => return ⟨src.home, ← formalWord? i, some fmt, .read dst.home⟩
  | .load dst src i => return ⟨src.home, ← formalWord? i, none, .read dst.home⟩
  | .byteStore dst i value fmt => return ⟨dst.home, ← formalWord? i, some fmt, .write (← formalWord? value)⟩
  | .store dst i value => return ⟨dst.home, ← formalWord? i, none, .write (← formalWord? value)⟩
  | .call name [] args [] =>
    let a ← callee name
    let actual := fun (i : Nat) => (args[i]?).map SSA.Binding.home
    let word : Arg → Option Arg
      | .lit n => some (.lit n)
      | .reg i => do
        let .value _ (some v) .. ← args[i]? | none
        formalWord? (.use v)
    let payload ← match a.payload with
      | .read dst => AccessPayload.read <$> actual dst
      | .write value => AccessPayload.write <$> word value
    return ⟨← actual a.view, ← word a.index, a.layout, payload⟩
  | _ => none

private inductive AccessState where
  | before | committed | refused
  deriving BEq, Inhabited

/-- Copies already share an SSA definition. A join carries the read only when
    every incoming value has that meaning. Resolve demanded block arguments once. -/
private def readResults (p : CheckedProc) (loads : Std.HashSet SSA.Value) (returns : List SSA.Value) : Bool := Id.run do
  if returns.all loads.contains then return true
  let params := Std.HashMap.ofList (p.graph.parameters.toList.map fun phi => (phi.value,phi.inputs))
  let mut known := loads
  let mut active : Std.HashSet SSA.Value := {}
  let mut work := returns.map (·,false)
  while !work.isEmpty do
    let (value,leaving) :: rest := work | break
    work := rest
    if leaving then known := known.insert value; active := active.erase value; continue
    if known.contains value then continue
    let some incoming := params[value]? | return false
    if incoming.isEmpty || active.contains value then return false
    active := active.insert value
    work := incoming.foldl (fun ws v => (v,false) :: ws) ((value,true) :: work)
  return true

/-- All paths must perform the same access exactly once, return its outcome
    and publish its result unchanged. No earlier write can be skipped. -/
def ExactAccess.ofProc? (p : CheckedProc) (callee : String → Option ExactAccess) : Option ExactAccess := do
  guard (p.decl.nativeLeaf.isNone && !p.code.isEmpty)
  let args := p.decl.args.toArray
  let [view] := (List.range args.size).filter (fun i => args[i]!.ty.isByteView || args[i]!.ty == .owner) | none
  let outputs := (List.range args.size).filter (fun i => p.decl.isFreshSuccessResult args[i]!)
  guard (outputs.length ≤ 1)
  let result := outputs.head?
  guard (args.toList.zipIdx.all fun (s,i) =>
    if some i == result then s.ty == .word
    else s.live && p.decl.liveOnExit true s && p.decl.liveOnExit false s && (i == view || s.ty == .word))
  let localWord := fun i => i ≥ args.size &&
    (p.decl.locals[i-args.size]?).any fun s => s.ty == .word && s.placeHome.isNone
  let mut found : Option ExactAccess := none
  let mut loads : Std.HashSet SSA.Value := {}
  let mut returns := []
  let mut seen : Std.HashMap Nat AccessState := {}
  let mut active : Std.HashSet Nat := {}
  let mut work := [(0, AccessState.before, false)]
  while !work.isEmpty do
    let (pc,state,leaving) :: rest := work | break
    work := rest
    if leaving then active := active.erase pc; continue
    guard (!active.contains pc)
    if let some previous := seen[pc]? then
      guard (state == previous)
      continue
    seen := seen.insert pc state
    active := active.insert pc
    work := (pc,state,true) :: work
    let site ← p.graph.sites[pc]?
    match site.instruction with
    | .jump next => work := (next,state,false) :: work
    | .step op yes no =>
      if let some a := access? callee op then
        guard (state == .before)
        guard (a.view == view)
        let mut action := a
        match a.payload with
        | .read dst =>
          let out ← result
          guard (dst == out || localWord dst)
          loads := loads.insert (.result pc dst true)
          action := {a with payload := .read out}
        | .write _ => guard result.isNone
        guard (found.all (· == action))
        found := some action
        work := (yes,.committed,false) :: (no,.refused,false) :: work
        continue
      match op with
      | .cmp .. => work := (yes,state,false) :: (no,state,false) :: work
      | .set dst _ =>
        guard (localWord dst.home || (some dst.home == result && state == .committed))
        work := (yes,state,false) :: work
      | .clear dst | .drop dst =>
        guard (localWord dst.home)
        work := (yes,state,false) :: work
      | _ => none
    | .ret true =>
      guard (state == .committed)
      if let some out := result then
        let returned ← site.returns.find? (·.home == out)
        returns := returned.value :: returns
    | .ret false => guard (state == .refused)
    | .fault => none
  guard (readResults p loads returns)
  found

end Vive.Core
