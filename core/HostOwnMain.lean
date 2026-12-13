import Vive.Compiler.CommandSource
import Vive.Compiler.HostMetadata
import Vive.Core.HostOwnedExport

open Vive.Core

def main : List String → IO UInt32
  | [source, config, metadata, output] => do
    try
      let manifest ← IO.FS.readFile metadata
      let input ← Vive.Compiler.CommandSource.capture source
      let p ← Vive.Compiler.checkFiles input.files (Vive.Compiler.bindHostMetadata input.files manifest)
      let units ← IO.ofExcept <| Native.HostOwning.bundle p (← IO.FS.readFile config) (input.resolve p)
      IO.FS.createDirAll output
      for (file, text) in units do IO.FS.writeFile (System.FilePath.mk output / file) (text ++ "\n")
      return (0 : UInt32)
    catch e =>
      IO.eprintln (toString e)
      return (1 : UInt32)
  | _ => do
    IO.eprintln "usage: nativeOwn SOURCE API HOST_METADATA OUTPUT"
    return (2 : UInt32)
