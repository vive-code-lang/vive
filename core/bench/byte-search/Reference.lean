import Vive.Values.Run

open Vive.Values

def main (args : List String) : IO Unit := do
  let p ← IO.ofExcept (check (← readProgram args.head!))
  let mut calls := 0
  for n in [0, 1, 7, 8, 9, 16, 17, 31, 32, 41] do
    let xs := (List.range n).map (fun i => ((i * 13 + n) % 17).toUInt8)
    let buf : ByteArray := ⟨xs.toArray⟩
    for start in [0, 1, 6, 7, 8, 15, 16, n, n + 1, 0xffffffffffffffff] do
      for value in [0, 1, 2, 9, 16, 17, 255, 256] do
        let found := (xs.drop start).findIdx? (fun x => x.toNat == value)
        let position := (found.map (· + start)).getD n
        let (r, memory) ← IO.ofExcept (runHostObserved p "byte_find"
          [.bytes buf, .word start.toUInt64, .word value.toUInt64])
        unless r.ok && r.word == some position.toUInt64 && r.fault.isNone && memory.map ByteArray.data == #[buf.data] do
          throw (IO.userError s!"size {n}, start {start}, byte {value}: {repr r}")
        calls := calls + 1
  IO.println s!"{calls} reference searches and borrowed inputs matched"
