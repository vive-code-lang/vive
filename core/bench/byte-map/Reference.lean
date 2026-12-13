import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def source := r#"proc transform in x:word ok = err =
  locals held:owner
  eq x 3 -> refuse next
next:
  eq x 4 -> abort done
abort:
  owner.new held 1 else refuse
  fault
done:
  return ok
refuse:
  return err
end
proc same in x:word ok = err =
  return ok
end
pub map widen u16be u32le transform
pub map narrow u32le u16be same
pub map reverse64 u64le u64be same
map swap u16le u32be same
pub proc nested in src:bytes dst:mutbytes out?:word ok = out err =
  call swap src dst out else bad
  return ok
bad:
  return err
end
pub map bytecopy u8 u8 same
"#

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def expect (p : Checked) (name : String) (input before after : List UInt8)
    (result : Option UInt64) (fault := false) : IO Unit := do
  let (r, views) ← IO.ofExcept <| runHostObserved p name [.bytes (bytes input), .mutbytes (bytes before)]
  unless r.ok == result.isSome && r.word == result && r.fault.isSome == fault &&
      views.map ByteArray.data == #[input.toArray, after.toArray] do
    throw (IO.userError s!"wrong {name} result for {input}: {repr r}, bytes {views.map ByteArray.data}")
  if fault && r.ownersReleased.size != 1 then throw (IO.userError "callee fault did not release its allocation")

private def expectError (result : Result Checked) (message : String) : IO Unit := do
  match result with
  | .error err => unless (err.splitOn message).length > 1 do throw (IO.userError s!"expected {message}, got {err}")
  | .ok _ => throw (IO.userError s!"expected failure: {message}")

private def reject (text message : String) := expectError (Vive.Compiler.fromFiles {texts := [("bad.vive", text)]}) message

def main : IO Unit := do
  let parsed := (← IO.ofExcept (Vive.Frontend.fromFiles {texts := [("maps.vive", source)]})).program
  let p ← IO.ofExcept (check parsed)
  expect p "widen" [1, 2, 5, 6] [9,9,9,9,9,9,9,9,9] [2,1,0,0,6,5,0,0,9] (some 8)
  expect p "widen" [] [42] [42] (some 0)
  expect p "widen" [1,2,5] [9,9,9,9] [9,9,9,9] none
  expect p "widen" [1,2,5,6] [9,9,9,9,9] [9,9,9,9,9] none
  -- A refusal or fault in the second mapper retains the completed first element.
  for x in ([3,4] : List UInt8) do
    expect p "widen" [1,2,0,x] [9,9,9,9,9,9,9,9] [2,1,0,0,9,9,9,9] none (x == 4)
  expect p "narrow" [1,0,0,0,0,0,1,0] [9,9,9,9] [0,1,9,9] none
  expect p "reverse64" [1,2,3,4,5,6,7,255] [0,0,0,0,0,0,0,0] [255,7,6,5,4,3,2,1] (some 8)
  expect p "nested" [1,2] [9,9,9,9] [0,0,2,1] (some 4)
  -- Programmatic clients cannot attach a replacement body to a map declaration.
  let forged := parsed.procs.map fun d => if d.name == "bytecopy" then
    { d with body := #[{ location := d.location, content := ["return", "err"] }], labels := [] } else d
  let checked ← IO.ofExcept (check { parsed with procs := forged })
  expect checked "bytecopy" [42] [9] [42] (some 1)
  let maps := source.replace "transform in x:word ok = err =" "transform in x:word ok = err = !{spawn}"
  reject maps "S_EFFECT"
  let granted := maps.replace "u32le transform" "u32le transform !{spawn}"
  let authorized ← IO.ofExcept <| Vive.Compiler.fromFiles {texts := [("maps.vive", granted)]}
  expect authorized "widen" [1,2] [9,9,9,9] [2,1,0,0] (some 4)
  reject (source ++ "map bad u24 u8 same") "unknown byte layout 'u24'"
  reject (source ++ "map bad u8 u8 missing") "unknown map procedure 'missing'"
  reject (source ++ "map bad u8 u8 nested") "must accept one in-place word"
  reject (source.replace "proc same in x:word ok = err =" "proc same in x:word ok = err -")
    "must retain one in-place word on both exits"
  reject (source.replace "proc same in" "proc same<T> in") "must retain one in-place word on both exits"
  expectError (Vive.Compiler.fromFiles {texts := [("library.vive", source), ("client.vive", "map leak u8 u8 same")]})
    "procedure 'same' is private to its module"
  IO.println "byte maps: endian layouts, preflight, checked narrowing, partial writes, faults and mapper signatures passed"
