import Reference

open Vive.IEEE

private def calculate (p : Precision) (op : String) (x y z : Nat) : Option Nat := do
  let a := BitVec.ofNat p.width x
  let b := BitVec.ofNat p.width y
  let c := BitVec.ofNat p.width z
  let result ← match op with
    | "bits" => some a
    | "neg" => some (negate p a)
    | "add" => some (add p a b)
    | "sub" => some (sub p a b)
    | "mul" => some (mul p a b)
    | "div" => some (div p a b)
    | "fma" => some (fma p a b c)
    | "u64" => some (ofWord p x.toUInt64)
    | "from32" => some (convert .binary32 p (BitVec.ofNat 32 x))
    | "from64" => some (convert .binary64 p (BitVec.ofNat 64 x))
    | _ => none
  return result.toNat

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [width, op, xs, ys, zs] := line.trim.splitOn " " | throw (IO.userError "five fields expected")
    let p ← match width with
      | "32" => pure Precision.binary32
      | "64" => pure Precision.binary64
      | _ => throw (IO.userError "expected 32 or 64")
    let some result := (do calculate p op (← xs.toNat?) (← ys.toNat?) (← zs.toNat?)) |
      throw (IO.userError "invalid operation or word")
    out.putStrLn (toString result)
