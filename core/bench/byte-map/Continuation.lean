import Vive.Compiler.Load
import Vive.Core.Native
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Reference.Host

open Vive.Core

private def selected (g : Checked) (p : CheckedProc) :=
  (Loops.discover p).regions.findSome? fun r => do
    let e ← Loops.Ordered.elements? g p r.header
    guard (e.identity && e.input.bytes == e.output.bytes && e.input.bigEndian != e.output.bigEndian)
    return (r.header,e)

private def changedBodies (p : Checked) (proc : CheckedProc) : IO Unit := do
  let some (head,_) := selected p proc | throw (IO.userError "missing canonical pair")
  let .step _ body finish := proc.code[head]! | throw (IO.userError "missing map header")
  let .step (.byteLoad dst src _ layout) yes no := proc.code[body]! | throw (IO.userError "missing read")
  let .step (.bin .add cursor arg _) more bad := proc.code[body+1]! | throw (IO.userError "missing cursor advance")
  let isBack (pc : Nat) : Bool :=
    match (proc.code[pc]? : Option Instr) with
    | some (Instr.jump target) => pc ≥ body && target == head
    | _ => false
  let some back := (List.range proc.code.size).find? isBack | throw (IO.userError "missing backedge")
  for code in [proc.code.set! body (.step (.byteLoad dst src (.lit 0) layout) yes no),
               proc.code.set! (body+1) (.step (.bin .add cursor arg (.lit 1)) more bad),
               proc.code.set! back (.jump finish)] do
    if (selected p (proc.withCode code)).isSome then
      throw (IO.userError "changed input offset, cursor stride or exit was optimized")

/-- Exercise an internal entry without the public disjoint-loan preflight.
    Its worker still uses the scalar and descriptor ABI selected by lowering. -/
private def internalExport (p : Checked) (name : String) : Result String := do
  let lowering ← Native.Lowering.prepare (← p.reachable name) name "vv_inner_" false
  let unit ← lowering.render
  let inputs := lowering.inputs.getD name []
  let arg := fun i view => if inputs.contains i then view else "&" ++ view
  let signature := s!"bool inner_{name}(const uint8_t *s, size_t n, uint8_t *d, size_t m, uint64_t *out)"
  let shim := signature ++ " {\n    vv_bytes src = {s,n}; vv_mutbytes dst = {d,m};\n    return " ++
    lowering.toModule.symbol name ++ "(" ++ arg 0 "src" ++ ", " ++ arg 1 "dst" ++ ", out);\n}"
  return Native.exportHeader lowering.fpEnvironment ++ "\n" ++ unit.render ++ "\n" ++ shim ++ "\n"

def main (args : List String) : IO Unit := do
  let [file, directory] := args | throw (IO.userError "expected map source and output directory")
  let p ← Vive.Compiler.load file
  for name in ["forward_pair","backward_pair","forward32","backward32",
      "forward64","backward64","fallible_pair"] do
    let some proc := p.procs.find? (·.decl.name == name) | throw (IO.userError name)
    let plan := (selected p proc).isSome
    unless plan == (name != "fallible_pair") do throw (IO.userError s!"unexpected selection in {name}")
    if plan then changedBodies p proc
  let mut cases := 0
  for name in ["marked","refused","fallible_pair"] do
    let unit ← IO.ofExcept (emitExport p name ("vive_" ++ name))
    IO.FS.writeFile ((directory : System.FilePath) / (name ++ ".c")) (unit ++ "\n")
    IO.FS.writeFile ((directory : System.FilePath) / (name ++ "_internal.c")) (← IO.ofExcept (internalExport p name))
    if name == "fallible_pair" then
      let (r, mem) ← IO.ofExcept (runHostObserved p name
        [.bytes ⟨#[1,0,0x34,0x12,2,0]⟩, .mutbytes ⟨#[9,9,9,9,9,9]⟩])
      unless !r.ok && r.fault.isNone && mem[1]!.data == #[0,1,9,9,9,9] do
        throw (IO.userError "partial mapper refusal lost preceding writes")
      cases := cases+1
    else
      for n in [0,1,2,3,4,6,8,15,16,32,65] do
        let src : ByteArray := ⟨(List.range n |>.map (fun i => (7+13*i).toUInt8)).toArray⟩
        for capacity in [0,1,n-1,n,n+3] do
          let dst : ByteArray := ⟨Array.replicate capacity (0x59 : UInt8)⟩
          let (r, mem) ← IO.ofExcept (runHostObserved p name [.bytes src, .mutbytes dst])
          let whole := n % 2 == 0 && n ≤ capacity
          let mut want := dst
          if whole then
            for i in [:n/2] do
              want := (want.set! (2*i) src[2*i+1]!).set! (2*i+1) src[2*i]!
            if n > 0 then want := want.set! 0 173
          let ok := whole && name == "marked"
          let outputs := if ok then [(n+17).toUInt64] else []
          unless r.fault.isNone && r.ok == ok && r.outputs.map Prod.snd == outputs &&
              r.ownersCreated == 1 && r.ownersReleased == #[0] &&
              mem.map ByteArray.data == #[src.data,want.data] do
            throw (IO.userError s!"{name}/{n}/{capacity}: {repr r}")
          cases := cases+1
  IO.println s!"{cases} checked machine continuations"
