-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import Vive.Core.Declarations.Interface
import Vive.Core.Declarations.Requirements
import Vive.Core.IR.CaseFields
import Vive.Core.IR.ExitMasks

/-! Caller-visible declarations of a checked Core program. -/
namespace Vive.Core.Declarations

private def receiverBinding (params : List String) (procs : Std.HashMap String Proc) (entry : Ty × String) :
    Option ReceiverBinding := do
  let impl ← procs[entry.2]?
  let required := fun (bounds : List String) =>
    (params.zip impl.params).filterMap fun (source, target) => if bounds.contains target then some source else none
  return ⟨entry.1, required impl.keyParams, required impl.orderParams⟩

def procedure (name : String) (d : Proc) (view : RequirementView) (explain : Bool) : Procedure :=
  let methods := view.methods
  let uses := view.forProcedure d
  let unconditional := fun k n => uses.any fun u => u.selectedBody.isNone && u.goal == .property k (.var n)
  let keys := d.params.filter fun n => d.keyParams.contains n || unconditional .key n
  let orders := d.params.filter fun n => !keys.contains n && (d.orderParams.contains n || unconditional .order n)
  let requirements := uses.filter fun u => match u.selectedBody, u.goal with
    | none, .property .order (.var n) => !keys.contains n
    | _, _ => true
  { name, params := d.params, keyParams := keys, orderParams := orders, requirements, explainRequirements := explain
    deadlockFree := d.deadlockFree
    defaultOverrides := ((methods.lookup d.name).filter (·.hasDefault)).toList.flatMap (fun b => b.targets.reverse.map Prod.fst)
    floatParam? := if d.floatFamily then d.params.head? else none
    methodBindings? := if d.isMethod then (methods.lookup d.name).map fun b => b.targets.reverse.map (·.1) else none
    interfaceMember? := d.interfaceMember
    methodFamilies? := do
      let b ← methods.lookup d.name
      guard (!b.families.isEmpty)
      return b.families.reverse.map fun (name,f) => Ty.named name (f.params.map Ty.var) :: f.associated
    methodReceiverBindings? := do
      let b ← methods.lookup d.name
      guard (!b.receivers.isEmpty)
      return b.receivers.reverse.filterMap (receiverBinding d.params.tail view.procedures)
    formals :=
      let width := d.args.length
      d.withExitMasks width fun ok err =>
      Analysis.withMembers width d.valueInputs fun byValue =>
        d.args.map fun a =>
          let choices := a.origins.bind fun o => if o matches .alternatives .. then some o.roots else none
          ⟨a.name, a.ty, a.live, ok a.name, err a.name, a.exactRoot?, choices, a.productRoots?,
           if byValue a.name then some true else none⟩ }

private def nominal (records : List Record) (origin : Option String) (r : Record) : Nominal :=
  let origin := origin.map fun file => r.layoutAuthority ⟨file,some file⟩
  let fields := r.fields.filterMap fun f =>
    if r.canReadFieldFrom origin f.name then some ⟨f.name, f.ty⟩ else none
  { name := r.name, params := r.params, resource := r.isResource, hostOwned := r.isHostOwned,
    anchor := r.anchor, anchorView? := r.anchor.map Ty.anchorView,
    anchorField? := if r.canOpenFrom origin then r.anchorField else none,
    pairedRoots? := r.pairRoots? records (r.params.map Ty.var),
    pairedFields? := if r.canOpenFrom origin then r.pairedFields else none,
    constructible := r.canOpenFrom origin, fields := if r.cases.isEmpty then fields else []
    alternatives := if r.openCases || r.canOpenFrom origin then
      (r.casesAt (r.params.map Ty.var)).map fun (name,fs) => (name,fs.map (·.1.ty))
      else []
    uses := r.derives.map ValueUse.spelling
    openMethods := r.vtable.map Prod.fst
    hostView := r.isHostView, reprC := r.reprC, alignment := r.alignment, allocator := r.allocator,
    disposer := r.disposer }

private def requirementView (methods : MethodTable) (rows : Requirements.Table)
    (procs : List Proc) (records : List Record) (caller : Option LocalNames) : RequirementView :=
  let byName := if methods.isEmpty && rows.isEmpty then {} else
    procs.foldl (fun index d => index.insert d.name d) ({} : Std.HashMap String Proc)
  ⟨methods, rows, byName, records, caller⟩

/-- Check the whole program. An external client sees public declarations; a supplied
    origin sees that module's lexical scope. Both use original source spellings. -/
def ofProgram (p : Program) (callerOrigin : Option String := none) : Result Interface :=
  withRequirements p fun scope methods _ rows =>
    let entries := (p.procs.zip scope.procs).filterMap fun (source, authored) => do
      let visible ← match callerOrigin with
        | none => scope.publics[source.name]?
        | some origin => (scope.resolveCall ⟨origin,some origin⟩ source.name).toOption
      guard (visible.name == authored.name)
      return (source.name, authored)
    let caller := callerOrigin.map fun origin =>
      let names := entries.foldl (fun names (name,d) => names.insert d.name name) ({} : Std.HashMap String String)
      {origin, names : LocalNames}
    let view := requirementView methods rows scope.procs p.records caller
    let procedures := entries.map fun (name,d) => procedure name d view (callerOrigin == some d.origin)
    -- Checking topologically orders records for layout. Preserve declaration order,
    -- including forward references, from the now-checked program.
    ⟨procedures, p.records.map (nominal p.records callerOrigin), []⟩

/-- Project the already admitted package vocabulary for Surface provider bindings. -/
def ofChecked (p : Checked) (rows : Requirements.Table) : Interface := Id.run do
  let procs := p.procs.map (·.decl)
  let view := requirementView p.methods rows procs p.records none
  return ⟨(procs.filter (!·.isPrivate)).map (fun d => procedure d.name d view false),
          p.records.map (nominal p.records none), []⟩

end Vive.Core.Declarations
