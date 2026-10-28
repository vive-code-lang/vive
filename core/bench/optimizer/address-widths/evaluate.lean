import Vive.Values.ByteRanges.NativeWordBounds

open Vive.Values.ByteRanges
open Vive.Values.ByteRanges.AddressWord

private def row (a b : Bool) (alo ahi blo bhi : Nat) (over : Bool) : String :=
  String.intercalate " " ([a.toNat, b.toNat, alo, ahi, blo, bhi, (a && b && over).toNat].map toString)

private def wordResult (p n : BitVec w) (alignment : Nat) : String :=
  match wordRange? p n alignment with
  | some r => s!"1 {r.bytes.toNat}"
  | none => "0 0"

private def eval32 (alignment : Nat) (p n q m : UInt32) : String :=
  let a := bounds32 p n
  let b := bounds32 q m
  row (opens32 p n) (opens32 q m) a.1.toNat a.2.toNat b.1.toNat b.2.toNat (overlaps32 p n q m) ++ " " ++ wordResult p.toBitVec n.toBitVec alignment

private def eval64 (alignment : Nat) (p n q m : UInt64) : String :=
  let a : View := ⟨p, n, .read⟩
  let b : View := ⟨q, m, .write⟩
  let (alo, ahi) := bounds a
  let (blo, bhi) := bounds b
  row (opens a) (opens b) alo.toNat ahi.toNat blo.toNat bhi.toNat (boundsOverlap a b) ++ " " ++ wordResult p.toBitVec n.toBitVec alignment

def main (args : List String) : IO Unit := do
  let [width, align, file] := args | throw (IO.userError "expected width, alignment and case file")
  let some alignment := align.toNat? | throw (IO.userError "invalid alignment")
  let eval ← match width with
    | "32" => pure (fun p n q m : Nat => eval32 alignment p.toUInt32 n.toUInt32 q.toUInt32 m.toUInt32)
    | "64" => pure (fun p n q m : Nat => eval64 alignment p.toUInt64 n.toUInt64 q.toUInt64 m.toUInt64)
    | _ => throw (IO.userError "expected width 32 or 64")
  for line in (← IO.FS.lines file) do
    let [some p, some n, some q, some m] := (line.splitOn " ").map String.toNat?
      | throw (IO.userError s!"invalid row {line}")
    IO.println (eval p n q m)
