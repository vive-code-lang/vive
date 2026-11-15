import Vive.Core.TableRows
import Vive.Core.Run
import Vive.Compiler.Reference
import Vive.Compiler.Native
import Vive.Compiler.LocalExports
import Vive.Core.Native.RustBindings

open Vive

private def process (path : String) (action : Vive.Core.Checked → Frontend.Result String) : IO UInt32 := do
  try
    IO.println (← IO.ofExcept (action (← Compiler.load path)))
    return (0 : UInt32)
  catch err => IO.eprintln (toString err); return (1 : UInt32)

private def withExports (path : String) (symbols flags : List String)
    (write : (String → String → Frontend.Result C.Export) → IO Unit) (binding : Option Core.Native.BorrowedABI.Request := none) : IO UInt32 := do
  try
    let options ← Compiler.exportOptions symbols flags
    let emit ← IO.ofExcept (Compiler.exporter (← Compiler.load path (choices := options.modules)) symbols options.trusted options.valueRoots (← Compiler.loopPolicy) options.optimizer options.workspaceRoots binding)
    write fun proc symbol => emit proc symbol .external
    return (0 : UInt32)
  catch e => IO.eprintln s!"{path}: {e}"; return (1 : UInt32)

private def writeCompanion (path : System.FilePath) (openings : List String) (contents : Option String) : IO Unit := do
  if let some source := contents then
    IO.FS.writeFile path source
  else if ← path.pathExists then
    if (← path.metadata).type == .file then
      let starts := openings.map String.toUTF8
      let size := starts.foldl (fun n s => max n s.size) 0
      let bytes ← IO.FS.withFile path .read fun handle => handle.read size.toUSize
      if starts.any (fun s => (bytes.extract 0 s.size).data == s.data) then IO.FS.removeFile path

private inductive Bindings where
  | none
  | raw
  | borrowed (request : Core.Native.BorrowedABI.Request)

private def exportMany (path : String) (out : System.FilePath) (args : List String) (bindings : Bindings := .none) : IO UInt32 := do
  let (entries, flags) := args.span (!·.startsWith "--")
  let .ok pairs := Compiler.exportPairs entries | IO.eprintln "expected PROCEDURE C_SYMBOL pairs"; return 2
  if pairs.isEmpty then IO.eprintln "expected at least one export"; return 2
  let filenames := pairs.map fun (_, symbol) => symbol.toLower
  unless (Std.HashSet.ofList filenames).size == filenames.length do
    IO.eprintln "export filenames must be distinct ignoring case"; return 2
  let binding := match bindings with | .borrowed request => some request | _ => none
  withExports (binding := binding) path (pairs.map (·.2)) flags fun emit => do
    IO.FS.withTempDir fun dir => do
      let jobs ← pairs.mapM fun (proc,symbol) => IO.asTask do
        let unit ← IO.ofExcept (emit proc symbol)
        IO.FS.writeFile (dir / (symbol ++ ".c")) (unit.code ++ "\n")
        let binding := match bindings with
          | .none => none
          | .raw => unit.valueSignature.map (Core.Native.RustBindings.render symbol unit.requiresUnsafe)
          | .borrowed _ => unit.rustBinding.map (Core.Native.RustBindings.opening symbol ++ ·)
        let companions := [
          (".h", [Core.Native.HostABI.resultHeaderStart symbol, Core.Native.HostABI.hostHeaderStart symbol], unit.header),
          (".providers.h", [Core.Native.providerHeaderStart symbol], Core.Native.providerHeader? symbol unit.providers),
          (".rs", [Core.Native.RustBindings.opening symbol], binding)]
        for (ext,_,contents) in companions do
          if let some contents := contents then IO.FS.writeFile (dir / (symbol ++ ext)) contents
        return (Compiler.ExportNames.ofUnit unit, companions.map fun (ext,starts,data) => (ext,starts,data.isSome))
      let products ← Compiler.finishExports jobs
      IO.ofExcept (Compiler.checkExternalProviders (products.map Prod.fst))
      IO.FS.createDirAll out
      -- metadata follows links, so a dangling link can look absent. Snapshot
      -- directory names once rather than replacing such links by rename.
      let priorNames := (← out.readDir).foldl
        (fun names entry => names.insert entry.fileName) ({} : Std.HashSet String)
      let publish := fun (file : String) => do
        let target := out / file
        let prior ← EIO.toBaseIO target.metadata
        -- Preserve existing links and file permissions. New products usually
        -- transfer by rename. A cross-volume target uses the streaming copy.
        if let .error _ := prior then
          unless priorNames.contains file do
            try IO.FS.rename (dir / file) target; return
            catch _ => pure ()
        IO.FS.withFile target .write fun handle =>
          Compiler.copyTo (dir / file) (IO.FS.Stream.ofHandle handle)
      for (unit,companions) in products do
        publish (unit.symbol ++ ".c")
        for (ext,starts,present) in companions do
          let file := unit.symbol ++ ext
          if present then publish file else writeCompanion (out / file) starts none

private def executable (path : String) (flags : List String) (observe := false) : IO UInt32 := do
  try
    let options ← Compiler.exportOptions [] flags
    let graph ← Compiler.load path (choices := options.modules)
    let unit ← IO.ofExcept (Compiler.executable graph observe (← Compiler.loopPolicy) options.trusted options.optimizer)
    IO.println unit.render
    return 0
  catch e => IO.eprintln s!"{path}: {e}"; return 1

def main : List String → IO UInt32
  | "bind-rust" :: "--host" :: host :: "--members" :: file :: path :: out :: args => do
    try
      let members ← IO.ofExcept (HostView.Member.parse (← IO.FS.readFile file))
      exportMany path out args (.borrowed {host := some host, members})
    catch e => IO.eprintln (toString e); return (1 : UInt32)
  | "bind-rust" :: "--host" :: host :: path :: out :: args => exportMany path out args (.borrowed {host := some host})
  | "bind-rust" :: path :: out :: args => exportMany path out args (.borrowed {})
  | "export-local" :: args => Compiler.exportLocal args
  | "--observe" :: path :: flags => executable path flags true
  | ["tables", path] => do
    try
      let graph ← Compiler.load path
      IO.FS.withTempFile fun file name => do
        Core.writeTableRows graph file
        file.flush
        let out ← IO.getStdout
        Compiler.copyTo name out
        out.putStr "\n"
      return 0
    catch e => IO.eprintln (toString e); return 1
  | "reference" :: path :: flags => process path fun p => Compiler.reference p flags
  | "export" :: path :: proc :: symbol :: flags => do
    withExports path [symbol] flags fun emit => do IO.println (← IO.ofExcept <| emit proc symbol).code
  | "export-many" :: "--rust-bindings" :: path :: out :: args => exportMany path out args .raw
  | "export-many" :: path :: out :: args => exportMany path out args
  | path :: flags => executable path flags
  | _ => do IO.eprintln "usage: nativeC [--observe] FILE [flags] | nativeC tables FILE | nativeC reference FILE [flags] | nativeC export FILE PROCEDURE C_SYMBOL [flags] | nativeC bind-rust [--host RUST_TYPE [--members FILE]] FILE OUT_DIR (PROCEDURE C_SYMBOL)... | nativeC export-many [--rust-bindings] FILE OUT_DIR (PROCEDURE C_SYMBOL)... [flags] | nativeC export-local [--host-prototypes] [--inline-root C_SYMBOL]... FILE (PROCEDURE C_SYMBOL)... [flags] [--from FILE ...]\nnative flags: --without PASS | --use-module FROM TO | --trust-asm-module FILE | --trust-foreign-module FILE | --value-root C_SYMBOL | --workspace-root C_SYMBOL"; return 2
