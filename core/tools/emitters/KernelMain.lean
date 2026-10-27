import Vive.Kernel
import Vive.Shape

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.print Vive.Kernel.translationUnit
  | ["family", op, count] =>
    let query := match op with
      | "length" => some Vive.Shape.Query.length
      | "bytes" => some Vive.Shape.Query.bytes
      | _ => none
    if let (some q, some (n + 1)) := (query, count.toNat?) then
      IO.print (Vive.Shape.translationUnit q n)
    else
      IO.eprintln "expected family <length|bytes> <positive count>"
      return 1
  | _ =>
    IO.eprintln "usage: kernelC [family <length|bytes> <positive count>]"
    return 1
  return 0
