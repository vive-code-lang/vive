-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve
import Vive.Surface.Lowering.Emit
import Vive.Surface.Layout
import Vive.Surface.Frame.Callable
import Vive.Compiler.Package.Refinements

namespace Vive.Surface.Package
open Vive.Compiler.Package (WordContract CallContract)

private def laneName (name : String) (i : Nat) := if i == 0 then name else s!"{name}_{i}"

private def physical (env : TypeEnv) (ty : Ty) (name : String) (live byValue : Bool)
    (carrier := Layout.carrier env ty) : Array Source.Formal :=
  (Array.range (Layout.carrierCount env ty)).map fun i =>
    ⟨laneName name i,some carrier,live,byValue && carrier == "word",none⟩

private def limits (ty : Ty) (env : TypeEnv) : Option (Int × Int) :=
  if ty == .named "Bool" then some (0,1) else (env.domain ty).map (fun n => (n.lower,n.upper))

/-- A value uses its selected constructor's payload and canonical zero padding. Owned
    values travel through a single nominal place, outside the numeric refinement ABI. -/
private partial def ranges (env : TypeEnv) (ty : Ty) (offset : Nat) (edge : String)
    (guards : List (Nat × Nat) := []) : Array WordContract := Id.run do
  let bound := fun (lo hi : Int) => show Array WordContract from
    if lo == 0 && hi == 2^64-1 then #[] else
      #[⟨edge,offset,(lo % (2^64)).toNat,(hi % (2^64)).toNat,lo < 0 && 0 ≤ hi,guards⟩]
  if (Ownership.coreType? env ty).isSome then return #[]
  if let some (lo,hi) := limits ty env then return bound lo hi
  if env.isRecord ty then
    return (Layout.recordFields env ty).foldl (fun acc f => acc ++ ranges env f.type (offset+f.offset) edge guards) #[]
  if env.isOutcome ty then
    let arms := Layout.arms env ty
    let mut out := bound 0 (Int.ofNat (arms.size-1))
    let width := arms.foldl (fun n a => max n a.width) 0
    for a in arms do
      let active := guards ++ [(offset,a.ordinal)]
      for f in a.fields do out := out ++ ranges env f.type (offset+f.offset) edge active
      for lane in [a.width:width] do out := out.push ⟨edge,offset+1+lane,0,0,false,active⟩
    return out
  return #[]

structure ABI where
  layout : ProcedureLayout
  contract : CallContract
  producer : Option Provider.CallPlan

private def exitName (names : Array String) := Source.Exit.mk false names.toList

/-- Lay out a member exactly once for both the Core implementation header and Surface
    call emission. Split exits can share a payload home only at the same nominal type. -/
def memberABI (env : TypeEnv) (m : Interface) (f : Member) : Result ABI := do
  let symbol := memberName m.package m.name f.name.text
  let ty := env.signatures[symbol]!
  let site := s!"{(m.procedureSite f.name.text).1}:{f.name.line}: {m.name}.{f.name.text}"
  let mut formals := #[]
  let mut inputGroups := #[]
  let mut live := #[]
  let mut edits := #[]
  let mut consumed := #[]
  let mut contracts := #[]
  let loans := env.residentInputs.getD symbol #[]
  let mut ownerViews := #[]
  for ((n,t),i) in ty.params.zipIdx, mode in ty.modes do
    contracts := contracts ++ ranges env t formals.size "entry"
    let origin := (loans.find? (·.residentInput == i)).map (fun loan => ty.params[loan.parentInput]!.1)
    let (carrier,borrow) := Layout.inputCarrier env t mode origin
    if borrow then ownerViews := ownerViews.push i
    let slots := physical env t n true (mode == .value) carrier
    formals := formals ++ slots
    let names := slots.map (·.name)
    inputGroups := inputGroups.push names
    if mode == .edit then edits := edits ++ names
    if mode == .take then consumed := consumed ++ names else live := live ++ names
  let mut outputs := #[]
  let mut yes := live
  let mut no := live
  let mut projections := #[]
  let mut producer := none
  if let some role := env.residentProducers[symbol]? then
    -- An acquisition lends one fresh position only on success. The refusal
    -- carries a singleton, so no result word crosses the package boundary.
    let resident := env.residents[role]!
    let parent := ty.params[resident.parentInput]!.1
    let .result _ err := ty.result | throw s!"{site}: missing resident result"
    let refused := (env.domain err).get!.lower % (2^64)
    let mut slots ← formals.mapM fun formal => do
      let t ← Core.parseTy [] formal.type.get!
      return {name := formal.name, ty := t, entry := true, ok := true, err := true, loanFrom := none : Provider.Formal}
    let output := "result0"
    slots := slots.push {name := output, ty := ← Core.parseTy [] resident.carrier, entry := false,
                         ok := true, err := false, loanFrom := some parent}
    let loan := Provider.ResidentPlan.mk role resident.parentInput resident.parentInput formals.size
    producer := some {
      callee := symbol, formals := slots, inputs := Array.range formals.size,
      ownerViews, resident := some loan, ok := {outputs := #[loan.output]}, err := {singleton := some refused.toNat}}
    formals := formals.push {name := output, type := some (resident.carrier ++ "@" ++ parent), live := false}
    outputs := #[output]
    yes := yes ++ outputs
  else if f.exits.isEmpty then
    contracts := contracts ++ ranges env ty.result formals.size "ok"
    for (t,i) in (Layout.carriers env ty.result).toList.zipIdx do
      let n := s!"result{i}"
      formals := formals.push ⟨n,some t,false,false,none⟩
      outputs := outputs.push n
    yes := yes ++ outputs
  else
    let alts := Layout.arms env ty.result
    if alts.size != 2 || f.exits.size != 2 || f.exits[0]!.tag.text == f.exits[1]!.tag.text then
      throw s!"{site}: split exits must cover each of the two constructors exactly once"
    let mut assigned : Std.HashMap String (Nat × Ty) := {}
    for edge in ["ok","err"] do
      let some e := f.exits.find? (·.edge.text == edge) | throw s!"{site}: missing {edge} exit"
      let some a := alts.find? (·.tag == e.tag.text) | throw s!"{site}: missing constructor {e.tag.text}"
      if e.payload.size != a.fields.size then throw s!"{site}: {a.tag} needs {a.fields.size} payloads, got {e.payload.size}"
      let mut fields : Std.HashMap String Ty := {}
      for (n,field) in e.payload.zip a.fields do
        if let some old := fields[n.text]? then
          unless old == field.type do throw s!"{site}: exit output {n.text} has conflicting payload types"
        fields := fields.insert n.text field.type
      let mut edgeSlots := #[]
      for p in e.live do
        let some t := fields[p.text]? | throw s!"{site}: undeclared exit output {p.text}"
        for slot in physical env t p.text false false do
          if let some (_,old) := assigned[slot.name]? then
            if old != t then throw s!"{site}: {p.text} has different types on the two exits"
          else
            assigned := assigned.insert slot.name (formals.size,t)
            formals := formals.push slot
            outputs := outputs.push slot.name
          edgeSlots := edgeSlots.push slot.name
      let mut payload := #[]
      for (p,field) in e.payload.zip a.fields do
        let some (pos,_) := assigned[p.text]? | throw s!"{site}: missing output {p.text}"
        contracts := contracts ++ ranges env field.type pos edge
        payload := payload ++ (physical env field.type p.text false false).map (·.name)
      if edge == "ok" then yes := live ++ edgeSlots else no := live ++ edgeSlots
      projections := projections.push (⟨edge == "ok",a.ordinal,payload⟩ : ExitProjection)
  let logical : Source.LogicalCall := ⟨edits.toList,consumed.toList,
    (yes.extract live.size yes.size).toList,(no.extract live.size no.size).toList⟩
  let frame : Source.Signature := {entry := formals.toList.map .slot,ok := exitName yes,err := exitName no,logical := some logical}
  return ⟨{name := symbol,frame,inputs := inputGroups,outputs,ownerViews,isPrivate := false,
            checkedInputs := true,exits := if f.exits.isEmpty then none else some projections},
          ⟨symbol,site,contracts.toList,!f.exits.isEmpty,f.effects.any (·.text == "spawn")⟩,producer⟩

/-- Keep the interface's slot order and ownership but let a Core body choose local names. -/
def implementationHeader (l : ProcedureLayout) (actuals : List String) (site : String) : Result (List String) := do
  let args := l.frame.formals
  unless args.length == actuals.length && Vive.allDistinct actuals do
    throw s!"{site}: expected {args.length} distinct implementation formals"
  let mut names : Std.HashMap String String := {}
  let mut words := #["proc",l.name,"in"]
  for (s,n) in args.zip actuals do
    if n.endsWith "?" == s.live then throw s!"{site}: output formals must be marked vacant (?)"
    let name := if s.live then n else n.dropRight 1
    names := names.insert s.name name
  for (s,n) in args.zip actuals do
    if s.byValue then words := words.push "val"
    words := words.push (n ++ ":" ++ Frame.callPlaceType (s.type.getD "word") (fun root => names.getD root root))
  let cols := fun (e : Source.Exit) => if e.fields.isEmpty then ["-"] else e.fields.map (fun n => names.get! n)
  return words.toList ++ ["ok"] ++ cols l.frame.ok ++ ["err"] ++ cols l.frame.err

end Vive.Surface.Package
