import Vive.Source.Module
import Vive.Core.Optimize.Options

namespace Vive.Compiler

structure ExportOptions where
  optimizer : Core.Optimizer.Options := {}
  inputs : Array String := #[]
  trusted : List String := []
  workspaceRoots : List String := []
  valueRoots : List String := []
  modules : Source.Implementations := {}

/-- Preserve the spelling passed on the command line to observe symlink retargets. -/
def absoluteInputPath (path : String) : IO String := do
  return ((← IO.currentDir) / path).toString

/-- Module selection and foreign-code trust are independent and local to an export group. -/
def exportOptions (symbols : List String) : List String → IO ExportOptions
  | [] => pure {}
  | "--without" :: pass :: rest => do
    let options ← exportOptions symbols rest
    return {options with optimizer := ← IO.ofExcept (options.optimizer.disable pass)}
  | "--trust-asm-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    let options ← exportOptions symbols rest
    return {options with trusted := ("asm:" ++ canonical.toString) :: options.trusted,
                         inputs := options.inputs.push (← absoluteInputPath path)}
  | "--trust-foreign-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    let options ← exportOptions symbols rest
    return {options with trusted := canonical.toString :: options.trusted,
                         inputs := options.inputs.push (← absoluteInputPath path)}
  | "--use-module" :: source :: selected :: rest => do
    let src := (← IO.FS.realPath source).toString
    let dst := (← IO.FS.realPath selected).toString
    let options ← exportOptions symbols rest
    if options.modules.contains src then throw <| IO.userError s!"duplicate implementation for {src}"
    let inputs := options.inputs.push (← absoluteInputPath source)
    return {options with modules := options.modules.insert src dst,
                         inputs := inputs.push (← absoluteInputPath selected)}
  | "--workspace-root" :: symbol :: rest => do
    unless symbols.contains symbol do throw <| IO.userError s!"unknown workspace export symbol '{symbol}'"
    let options ← exportOptions symbols rest
    return {options with workspaceRoots := symbol :: options.workspaceRoots}
  | "--value-root" :: symbol :: rest => do
    unless symbols.contains symbol do throw <| IO.userError s!"unknown value export symbol '{symbol}'"
    let options ← exportOptions symbols rest
    return {options with valueRoots := symbol :: options.valueRoots}
  | _ => throw <| IO.userError "expected --use-module FROM TO, --trust-asm-module FILE, --trust-foreign-module FILE, --value-root C_SYMBOL or --workspace-root C_SYMBOL"

end Vive.Compiler
