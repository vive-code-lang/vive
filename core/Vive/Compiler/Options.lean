import Vive.Source.Module
import Vive.Core.Optimize.Options
import Vive.HostView.CBinding

namespace Vive.Compiler

structure ExportOptions where
  optimizer : Core.Optimizer.Options := {}
  inputs : Array String := #[]
  trusted : List String := []
  workspaceRoots : List String := []
  valueRoots : List String := []
  modules : Source.Implementations := {}
  cBinding : Option HostView.C.Binding := none

/-- Preserve the spelling passed on the command line to observe symlink retargets. -/
def absoluteInputPath (path : String) : IO String := do
  return ((← IO.currentDir) / path).toString

/-- Module selection and foreign-code trust are independent and local to an export group. -/
def readExportOptions : List String → IO ExportOptions
  | [] => pure {}
  | "--debug" :: rest => do
    let options ← readExportOptions rest
    return {options with optimizer := options.optimizer.withDebug {stepping := true}}
  | "--debug-info" :: rest => do
    let options ← readExportOptions rest
    return {options with optimizer := options.optimizer.withDebug {}}
  | "--without" :: pass :: rest => do
    let options ← readExportOptions rest
    return {options with optimizer := ← IO.ofExcept (options.optimizer.disable pass)}
  | flag@"--trust-region-module" :: path :: rest | flag@"--trust-asm-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    let options ← readExportOptions rest
    let kind := if flag == "--trust-region-module" then "region:" else "asm:"
    return {options with trusted := (kind ++ canonical.toString) :: options.trusted,
                         inputs := options.inputs.push (← absoluteInputPath path)}
  | "--trust-foreign-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    let options ← readExportOptions rest
    return {options with trusted := canonical.toString :: options.trusted,
                         inputs := options.inputs.push (← absoluteInputPath path)}
  | "--use-module" :: source :: selected :: rest => do
    let src := (← IO.FS.realPath source).toString
    let dst := (← IO.FS.realPath selected).toString
    let options ← readExportOptions rest
    if options.modules.contains src then throw <| IO.userError s!"duplicate implementation for {src}"
    let inputs := options.inputs.push (← absoluteInputPath source)
    return {options with modules := options.modules.insert src dst,
                         inputs := inputs.push (← absoluteInputPath selected)}
  | "--workspace-root" :: symbol :: rest => do
    let options ← readExportOptions rest
    return {options with workspaceRoots := symbol :: options.workspaceRoots}
  | "--value-root" :: symbol :: rest => do
    let options ← readExportOptions rest
    return {options with valueRoots := symbol :: options.valueRoots}
  | "--c-host" :: path :: rest => do
    let options ← readExportOptions rest
    if options.cBinding.isSome then throw <| IO.userError "expected one C host mapping per source group"
    let mapping ← IO.ofExcept ((HostView.C.Binding.parse (← IO.FS.readFile path)).mapError fun e => s!"{path}: {e}")
    return {options with cBinding := some mapping, inputs := options.inputs.push (← absoluteInputPath path)}
  | _ => throw <| IO.userError "expected --debug, --debug-info, --without PASS, --use-module FROM TO, --trust-region-module FILE, --trust-asm-module FILE, --trust-foreign-module FILE, --c-host FILE, --value-root C_SYMBOL or --workspace-root C_SYMBOL"

def ExportOptions.validate (options : ExportOptions) (symbols : List String) : IO Unit := do
  if options.workspaceRoots.isEmpty && options.valueRoots.isEmpty then return
  let names := Std.HashSet.ofList symbols
  for (kind,roots) in [("workspace",options.workspaceRoots), ("value",options.valueRoots)] do
    for symbol in roots do
      unless names.contains symbol do throw <| IO.userError s!"unknown {kind} export symbol '{symbol}'"

def exportOptions (symbols flags : List String) : IO ExportOptions := do
  let options ← readExportOptions flags
  options.validate symbols
  return options

end Vive.Compiler
