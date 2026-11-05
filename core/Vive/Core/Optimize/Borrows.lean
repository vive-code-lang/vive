-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.Optimize.Inputs

namespace Vive.Core.Borrows

/-- The original object, or a path into it. Equal contents in another home
    never make it a substitute for this address. -/
structure Location where
  base : Nat
  path : PlacePath := {}
  deriving BEq, Inhabited, Repr

private abbrev Facts := List (Nat × Location)

private def meet (a b : Facts) : Facts := a.filter fun (i,loc) => b.lookup i == some loc

private def written (op : Op) : List Nat :=
  op.foldOperands [] (fun xs role i => match role with
    | .write | .update | .take | .clear => i :: xs
    | _ => xs) (fun xs _ => xs)

private structure Transfer where
  writes : List Nat := []
  /-- A field projection extends its parent's path when the parent is known. -/
  borrow : Option (Nat × Location) := none
  clearAll : Bool := false
  deriving Inhabited

private def transfer (kept : InputPlan) (op : Op) : Transfer := match op with
  | .borrow dst src path => ⟨[dst],some (dst,⟨src,path⟩),false⟩
  | .call name _ args _ => {writes := kept.writes name args}
  | .bank .cleanup => {clearAll := true}
  | _ => {writes := written op}

private def Transfer.apply (t : Transfer) (facts : Facts) : Facts := Id.run do
  if t.clearAll then return []
  let out := if t.writes.isEmpty then facts else
    facts.filter fun (i,loc) => !t.writes.contains i && !t.writes.contains loc.base
  let some (dst,loc) := t.borrow | return out
  if loc.path.indirect then
    if let some parent := facts.lookup loc.base then
      return (dst,{parent with path := parent.path.extend loc.path.fieldsRev}) :: out
  return (dst,loc) :: out

/-- Intersect exact places on incoming edges. An ordinary call can replace
    actuals on either exit. A failed window preflight made no call. -/
private def origins (p : CheckedProc) (kept : InputPlan) : Option (Array (Option Facts)) := do
  guard <| p.code.any fun i => i matches .step (.borrow ..) ..
  let transfers := p.code.map fun i => match i with
    | .step op .. => transfer kept op
    | _ => {}
  Vive.Analysis.forward p.code.size [] meet fun pc before =>
    let ins := p.code[pc]!
    let after := transfers[pc]!.apply before
    (SSA.successors ins).map fun (dst,exit) => (dst, match exit,ins with
      | .preflight,_ => before
      | .refusal,.step (.call ..) .. => after
      | .refusal,_ => before
      | _,_ => after)

private def read (dst : Nat) (loc : Location) (word : Bool) : Op :=
  if !loc.path.indirect && loc.path.fieldsRev.isEmpty then
    if word then .set dst (.reg loc.base) else .scalar dst (.copy loc.base)
  else .scalar dst (.project loc.base loc.path)

private def whole (facts : Facts) (loan : Nat) : Option Nat := do
  let loc ← facts.lookup loan
  guard (!loc.path.indirect && loc.path.fieldsRev.isEmpty)
  return loc.base

private def observation (facts : Facts) : Op → Option Op
  | .borrow dst loan ⟨true,fields⟩ => do
    let origin ← facts.lookup loan
    return .borrow dst origin.base (origin.path.extend fields)
  | .readRef dst loan => (facts.lookup loan).map (read dst · true)
  | .scalar dst (.readOctet loan) => (facts.lookup loan).map (read dst · false)
  | .len d r => return .len d (← whole facts r)
  | .load d r i => return .load d (← whole facts r) i
  | .capacity d r => return .capacity d (← whole facts r)
  | .slen d r => return .slen d (← whole facts r)
  | .scap d r => return .scap d (← whole facts r)
  | .sfind d r i n => return .sfind d (← whole facts r) i n
  | .smask d r i => return .smask d (← whole facts r) i
  | .shas r i => return .shas (← whole facts r) i
  | .borrowCell d r i => return .borrowCell d (← whole facts r) i
  | .openSpan d r i n => return .openSpan d (← whole facts r) i n
  | .openSlice d r i n => return .openSlice d (← whole facts r) i n
  | _ => none

private abbrev Uses := Std.HashSet SSA.Value

private structure Demand where
  values : Uses := {}
  homes : Std.HashSet Nat := {}

/-- Most uses already have a name in the checked graph. A projected read can
    introduce a base that the old instruction did not read. In that case
    retain definitions of that reference home until the graph is rebuilt. -/
private def Demand.read (d : Demand) (p : CheckedProc) (pc i : Nat) (required := true) : Demand :=
  match p.graph.valueAt? pc i with
  | some v => {d with values := d.values.insert v}
  | none => if required then {d with homes := d.homes.insert i} else d

/-- Reference definitions keep their PCs under projection. Compute liveness
    on the rewritten uses before rebuilding SSA. A fallible cell lookup
    retains its original access and refusal even when its result is unused. -/
private def liveAddresses (p : CheckedProc) (body : Array Instr) (refs : Array Bool) : Uses := Id.run do
  let mut demand : Demand := {}
  let mut parents : Std.HashMap SSA.Value (List SSA.Value) := {}
  for param in p.graph.parameters do
    if param.value.home?.any (fun i => refs[i]!) then
      parents := parents.insert param.value (param.incoming.map Prod.snd)
  for h : pc in [:body.size] do
    match body[pc] with
    | .step (.borrow dst src _) .. =>
      if refs[src]! then
        if let some v := p.graph.valueAt? pc src then parents := parents.insert (.result pc dst true) [v]
        else demand := {demand with homes := demand.homes.insert src}
    | .step (.drop _) .. => pure ()
    | .step op .. =>
      demand := op.foldOperands demand (fun d role i =>
        if refs[i]! && role != .write && role != .clear then d.read p pc i (role != .actual) else d)
        (fun d _ => d)
    | .ret _ =>
      for use in p.graph.sites[pc]!.returns do
        if refs[use.home]! then demand := {demand with values := demand.values.insert use.value}
    | _ => pure ()
  let mut live := demand.values
  unless demand.homes.isEmpty do
    for h : pc in [:body.size] do
      if let .step (.borrow dst ..) .. := body[pc] then
        if demand.homes.contains dst then live := live.insert (.result pc dst true)
  let mut todo := live.toList
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    for parent in parents.getD v [] do
      unless live.contains parent do
        live := live.insert parent
        todo := parent :: todo
  return live

def lower (p : CheckedProc) (kept : InputPlan) : CheckedProc := Id.run do
  let some states := origins p kept | return p
  let mut code := p.code
  let mut changed := false
  for h : pc in [:p.code.size] do
    let .step op yes no := p.code[pc] | continue
    let some replacement := states[pc]!.bind (observation · op) | continue
    code := code.set! pc (.step replacement yes no)
    changed := true
  let refs := p.decl.slots.toArray.map (fun s => s.ty matches .ref _)
  let live := liveAddresses p code refs
  for pc in [:code.size] do
    let .step op yes _ := code[pc]! | continue
    match op with
    | .borrow dst .. =>
      unless live.contains (.result pc dst true) do
        code := code.set! pc (.jump yes)
        changed := true
    | .drop i =>
      -- A join may now receive a vacant reference on one arm. Clearing the
      -- descriptor works on both arms and has no referent disposal effect.
      if refs[i]! then code := code.set! pc (.step (.clear i) yes yes)
    | _ => pure ()
  return if changed then p.withCode code (kept.getD · []) else p

end Vive.Core.Borrows
