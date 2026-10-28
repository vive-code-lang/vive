import Vive.RustHost
import Vive.Values.Check
import Vive.Values.Syntax
import Vive.Values.Rust

def main : List String → IO UInt32
  | ["export", file, procedure] => do
    let input ← Vive.Values.readInput file
    let result := if input.usesStorage then do
        let program ← Vive.Values.parseProgram input.texts >>= Vive.Values.check
        Vive.Values.Rust.emit program procedure
      else Vive.RustHost.compile input.texts.head!.2 procedure
    match result with
    | .ok code => IO.println code; return 0
    | .error err => IO.eprintln s!"{file}: {err}"; return 1
  | _ => do
    IO.eprintln "usage: nativeRust export FILE PROCEDURE"
    return 2
