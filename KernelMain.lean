import Colang.Kernel
import Colang.Shape

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.print Colang.Kernel.translationUnit
  | ["family", op, count] =>
    let query := match op with
      | "length" => some Colang.Shape.Query.length
      | "bytes" => some Colang.Shape.Query.bytes
      | _ => none
    if let (some q, some (n + 1)) := (query, count.toNat?) then
      IO.print (Colang.Shape.translationUnit q n)
    else
      IO.eprintln "expected family <length|bytes> <positive count>"
      return 1
  | _ =>
    IO.eprintln "usage: kernelC [family <length|bytes> <positive count>]"
    return 1
  return 0
