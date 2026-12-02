-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Emit

namespace Vive.Surface
open Source

private def slotsFor (types : TypeEnv) (ty : Ty) (prefix_ : String) (start : Nat) : Array String :=
  let width := Layout.carrierCount types ty
  (Array.range width).map fun i => prefix_ ++ toString (start+i)

/-- Produce the physical signature common to a file export and its private workers.
    A result owns its slots only on normal completion. Inputs keep the declared modes. -/
def defaultLayout (types : TypeEnv) (fn : CheckedFunction) (symbol : String) (isPrivate := false) : ProcedureLayout := Id.run do
  if let .function {body := .framed p _,..} := fn.decl.value then
    let fs := p.frame.formals
    return {name := symbol, frame := p.frame, isPrivate, inputs := (fs.dropLast.map fun f => #[f.name]).toArray,
            outputs := #[fs.getLast!.name], checkedInputs := true}
  let outputs := slotsFor types fn.result "v" 0
  let mut next := outputs.size
  let mut inputs := #[]
  let mut fields : Array Field := #[]
  let mut retained := #[]
  let modes := (types.signatures[fn.decl.name.text]?).map (·.modes) |>.getD #[]
  -- A checked private duty unit takes a duty linked to its precise view.
  -- Use the same anchored frame in ordinary linking and explicit unit emission.
  let root := fn.params.findSome? (fun (_,ty) => types.pendingRoots[ty.spelling]?)
  for (_,ty) in fn.params do
    let duty := types.pendingRoots.contains ty.spelling
    let arg := if duty then #["duty"] else if root == some ty.spelling then #["root"]
      else slotsFor types ty "v" next
    inputs := inputs.push arg
    next := next + arg.size
  let residents := types.residentInputs.getD fn.decl.name.text #[]
  let mut ownerViews := #[]
  for ((_,ty),i) in fn.params.zipIdx do
    let mode := modes[i]?.getD .value
    let mut carrier := Lowering.coreKind types ty
    if let some loan := residents.find? (·.residentInput == i) then
      carrier := carrier ++ "@" ++ inputs[loan.parentInput]![0]!
    else if types.pendingRoots.contains ty.spelling then
      carrier := carrier ++ "@root"
    else if mode == .view && types.residents.values.any (·.parent == ty) then
      carrier := "ref<" ++ carrier ++ ">"
      ownerViews := ownerViews.push i
    for n in inputs[i]! do
      let byValue := (mode == .value && carrier == "word") || (ty matches .host _)
      fields := fields.push (.slot {name := n, type := some carrier, live := true, byValue})
      if mode != .take then retained := retained.push n
  for n in outputs do fields := fields.push (.slot {name := n, type := some (Lowering.coreKind types fn.result), live := false})
  let frame : Source.Signature := {
    entry := fields.toList
    ok := ⟨false,(retained++outputs).toList⟩
    err := ⟨false,retained.toList⟩ }
  return {name := symbol, frame, inputs, outputs, ownerViews, isPrivate}

/-- Native frames use numbered carriers. Keep source spellings separately so
    a debugger can display parameters without changing their calling convention. -/
def ProcedureLayout.sourceSlots (layout : ProcedureLayout) (f : CheckedFunction) : List (String × String) :=
  let names := fun (name : String) (slots : Array String) =>
    slots.toList.zipIdx.map fun (slot,i) =>
      (slot,if slots.size == 1 then name else name ++ "_" ++ toString i)
  let args := (f.params.toList.zip layout.inputs.toList).flatMap fun ((name,_),slots) => names name slots
  args ++ names "result" layout.outputs

private def fieldWords : Field → List String
  | .slot f => (if f.byValue then ["val"] else []) ++
    [f.name ++ (if f.live then "" else "?") ++ (f.type.map (":" ++ ·)).getD ""]
  | .capability s | .group s => [s]

private def exitWords (e : Exit) := if e.inheritEntry then "=" :: e.fields else if e.fields.isEmpty then ["-"] else e.fields

def ProcedureLayout.declaration (layout : ProcedureLayout) (path : String) (s : Site)
    (body : Array Line) : Declaration :=
  let args := layout.frame.entry.flatMap fieldWords
  let header := (if layout.isPrivate then ["private"] else []) ++ ["proc",layout.name,"in"] ++
    (if args.isEmpty then ["-"] else args) ++ ["ok"] ++ exitWords layout.frame.ok ++ ["err"] ++ exitWords layout.frame.err
  {header := ⟨s.line,header,some path,s.column⟩, body, procedure := some ⟨layout.name,layout.frame,false⟩}

end Vive.Surface
