import Vive.SourceFiles
import Vive.LowLevel
import Vive.Std.Native

/-! Experimental lowering of checked scalar leaves to safe Rust. This is not a
proved host-borrow bridge. The admitted subset cannot mutate or retain slices.
The renderer does not recognize specific procedure names or algorithms. -/
open Vive Language System
namespace RustProbe
private def word : Arg → String
  | .lit n => s!"{n}u64"
  | .reg i => s!"w{i}"
private def binary (a b : String) : Bin → String
  | .add => s!"{a}.wrapping_add({b})"
  | .sub => s!"{a}.wrapping_sub({b})"
  | .mul => s!"{a}.wrapping_mul({b})"
  | .band => s!"{a} & {b}"
  | .bxor => s!"{a} ^ {b}"
  | .shl => s!"{a}.wrapping_shl({b} as u32)"
  | .shr => s!"{a}.wrapping_shr({b} as u32)"
private def cmp : Cmp → String
  | .eq => "=="
  | .lt => "<"
  | .le => "<="
private def edge (source target : Nat) :=
  if target <= source then s!"continue 'loop{target};" else s!"break 'b{target};"
private def operation (ctx : Standard.Ctx) (pc yes no : Nat) : System.Op → Frontend.Result String
  | .set dst value => return s!"w{dst} = {word value}; {edge pc yes}"
  | .ctz dst value => return s!"w{dst} = {word value}.trailing_zeros() as u64; {edge pc yes}"
  | .bin fn dst a b => return s!"w{dst} = {binary (word a) (word b) fn}; {edge pc yes}"
  | .test c a b => return s!"if {word a} {cmp c} {word b} " ++ "{" ++ s!" {edge pc yes} " ++ "} else {" ++ s!" {edge pc no} " ++ "}"
  | .load dst src idx => return s!"match s{src}.get({word idx} as usize) " ++ "{ Some(&v) => {" ++ s!" w{dst} = v; {edge pc yes} " ++ "}, None => {" ++ s!" {edge pc no} " ++ "} }"
  | .move src dst =>
    if ctx.1.1[src]? == some .word then return s!"w{dst} = w{src}; {edge pc yes}"
    else throw "Rust probe cannot move or retain an owner"
  | .clear _ => return edge pc yes
  | _ => throw "Rust probe admits only scalar operations and read-only loads"
private def successors : Instr Standard.Op Standard.Cut → List Nat
  | .prim _ a b | .branch a b => [a,b]
  | .jump a => [a]
  | _ => []

/-- Natural loops and forward block exits remove per-instruction dispatch.
Irreducible control flow is rejected by this experimental backend. -/
private partial def region (code : Array String) (loops : Array Nat)
    (start stop : Nat) (inside : Option Nat := none) : String := Id.run do
  let mut accumulated := ""
  let mut pc := start
  while pc < stop do
    let stopLoop := loops[pc]!
    let (body, next) := if stopLoop > pc && inside != some pc then
      (s!"'loop{pc}: loop " ++ "{\n" ++ region code loops pc stopLoop (some pc) ++
        s!"\nbreak 'loop{pc};\n" ++ "}", stopLoop)
      else (code[pc]!, pc + 1)
    accumulated := s!"'b{pc}: " ++ "{\n" ++ accumulated ++ "\n}\n" ++ body
    pc := next
  return accumulated

def emit (p : LowLevel.Checked) (name : String) : Frontend.Result String := do
  let id ← Frontend.nameIndex "procedure" name p.names
  let some f := p.core[id]? | throw "missing procedure"
  p.checkHostEntry id f.entry.1.1.length
  unless f.entry.1.2 == {} && f.entry.2.1.isNone && f.entry.2.2.isNone do
    throw "Rust probe cannot receive capabilities"
  let outputs := f.exits.1.1.1.zipIdx.filterMap fun (k,i) => if k == .word then some i else none
  unless f.exits.1 == f.exits.2 do throw "Rust probe requires matching exit layouts"
  for (kind,i) in f.entry.1.1.zipIdx do
    if kind == .owner && f.exits.1.1.1[i]? != some .owner then
      throw "Rust probe requires every input owner to survive both exits"
  let args := f.entry.1.1.zipIdx.filterMap fun (k,i) => match k with
    | .owner => some s!"s{i}: &[u64]"
    | .word => some s!"a{i}: u64"
    | .vacant => none
  let resultTy := String.intercalate ", " ("bool" :: outputs.map fun _ => "u64")
  let ret (ok : Bool) := "return (" ++ String.intercalate ", " ((if ok then "true" else "false") :: outputs.map fun i => s!"w{i}") ++ ");"
  let mut lines := ["// Generated from checked Vive IR by RustProbe.lean.",
    "#[cfg(not(target_pointer_width = \"64\"))]",
    "compile_error!(\"Rust probe requires a 64-bit target\");",
    "#[allow(unused_assignments)]", "#[inline(always)]",
    s!"pub fn vive_leaf({String.intercalate ", " args}) -> ({resultTy}) " ++ "{"]
  for (kind,i) in f.entry.1.1.zipIdx do
    if kind != .owner then
      lines := lines ++ [s!"    let mut w{i}: u64 = " ++ (if kind == .word then s!"a{i}" else "0") ++ ";"]
  let mut loops := Array.replicate f.blocks.length 0
  for ((_,ins),pc) in f.blocks.zipIdx do
    for target in successors ins do
      if target <= pc then loops := loops.set! target (max loops[target]! (pc+1))
  for (endA,a) in loops.toList.zipIdx do
    if endA > a then
      for (endB,b) in loops.toList.zipIdx do
        if a < b && b < endA && endA < endB then
          throw "Rust probe requires nested natural loops"
      for ((_,ins),pc) in f.blocks.zipIdx do
        for target in successors ins do
          if a < target && target < endA && (pc < a || endA <= pc) then
            throw "Rust probe rejects jumps into the middle of a loop"
  let code ← f.blocks.zipIdx.mapM fun ((ctx,ins),pc) => do
    match ins with
    | .prim op yes no => do
      match ← Std.Native.lower op with
      | .system op => operation ctx pc yes no op
      | _ => throw "Rust probe cannot call a library"
    | .jump dest => pure (edge pc dest)
    | .ret ok => pure (ret ok)
    | _ => throw "Rust probe cannot call, fork or observe external branch state"
  return String.intercalate "\n" (lines ++ [region code.toArray loops 0 code.length, "}"])
end RustProbe

def main (args : List String) : IO UInt32 := do
  let [path, name] := args | IO.eprintln "usage: lake env lean --run RustProbe.lean FILE PROCEDURE"; return 2
  let doc ← Vive.readSource path
  match (do RustProbe.emit (← LowLevel.compileDocument doc) name) with
  | .ok code => IO.println code; return 0
  | .error err => IO.eprintln err; return 1
