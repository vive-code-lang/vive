import Vive.RustHost

def main : List String → IO UInt32
  | ["export", file, procedure] => do
    match Vive.RustHost.compile (← IO.FS.readFile file) procedure with
    | .ok code => IO.println code; return 0
    | .error err => IO.eprintln s!"{file}: {err}"; return 1
  | _ => do
    IO.eprintln "usage: nativeRust export FILE PROCEDURE"
    return 2
