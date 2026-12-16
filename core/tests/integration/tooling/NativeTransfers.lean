-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Parser
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Storage.Parser.Expression
import Vive.C.Views.Foreign.Handler
import Vive.C.Views.Public.Signature
import Vive.Compiler.Load
import Vive.Core.ByteRanges.Guards
import Vive.Core.KeyLower
import Vive.Core.Native.Transfers.Check
import Vive.Core.Native.Bounds

open Vive Core Reference

private def program := "
proc update in n:word ok = err =
  eq n 0 -> ok refused
ok:
  return ok
refused:
  set n 100
  return err
end
proc relay in n:word ok = err =
  call update n ?
  return ok
end
proc entry in n:word ok = err =
  call relay n ?
  return ok
end
proc compare in prefix:bytes suffix:bytes ok = err =
  return ok
end
proc partition in bytes:bytes i:word count:word ok = err =
  call compare bytes[0,i] bytes[i,count] ?
  return ok
end
"

private def test : Result Unit := do
  let p ← Compiler.fromSource program
  let g ← p.reachable "entry"
  let cert ← Native.Transfers.certify g "entry"
  let l := cert.lowering
  -- Only one refusal arm writes the slot, two frames below the caller.
  if (Native.Transfers.inspect {l with inputs := l.inputs.insert "relay" [0]}).isOk then
    throw "accepted an omitted write on a nested refusal"
  let g ← p.reachable "partition"
  let cert ← Native.Transfers.certify g "partition"
  let l := cert.lowering
  let some f := l.workerFrames.find? (·.proc.decl.name == "partition") | throw "missing worker"
  let e := l.emitter f
  let some (.step (.call n _ args ws) ..) := f.proc.code.find? (· matches .step (.call ..) ..)
    | throw "missing call"
  let child ← g.procedure n
  let (_,tests) ← e.callActuals n child.decl.args args ws
  unless tests.size == 1 do throw "the sibling window suffices to bound the prefix"
  let input := fun i => #[some (Value.byteView ⟨7,1,3⟩),some (.word i),some (.word 0)]
  let some (actual,_) ← prepareCall (input 3) args ws | throw "refused adjacent empty window"
  let plan ← Native.arguments e.typeAt e.callViews (l.inputs.getD n []) child.decl.args args ws
  let some (.byteView v) := (Native.Transfers.enter (input 3) plan)[1]! | throw "lost window"
  let some (.byteView w) := actual[1]! | throw "lost Reference window"
  unless v.start == 1 && v.length == 0 && w.start == v.start do throw "empty window changed parent address"
  unless (← prepareCall (input 4) args ws).isNone do throw "accepted an oversized prefix"

private def wideSignature (words : String) : Bool :=
  let header := "bool entry(" ++ words ++ "const uint8_t *p, size_t n, uint64_t *dst) { return true; }"
  (C.Views.Public.Parser.declaration header).any fun (sig,_) =>
    sig.inputs.getLast? == some ⟨.span false "uint8_t" 1 1,"p",some "n"⟩ && sig.outputs.map (·.name) == ["dst"]

-- Exercise the interpreter as well as the larger compiled transfer below.
#guard wideSignature (String.join ((List.range 8192).map fun i => s!"uint64_t x{i}, "))

#guard
  let atoms := List.replicate 8192 "!vv_byte_range_valid(p,n)"
  let rows := String.join (atoms.map fun a => "if (" ++ a ++ ") return false;")
  let final := String.intercalate " || " (atoms ++ ["vv_byte_ranges_overlap(p,n,dst,sizeof *dst)"])
  let text := "bool entry(const uint8_t *p, size_t n, uint64_t *dst) {" ++ rows ++
    "if (" ++ final ++ ") return false; vv_bytes a = {p,n}; uint64_t stage;" ++
    "if (!worker(a,&stage)) return false; *dst = stage; return true; }"
  (C.Objects.Public.Parser.parse [] text).any fun w =>
    w.tests == List.replicate (2 * atoms.length) ⟨.valid (.view 0 false),false⟩ ++
      [⟨.apart (.view 0 false) (.view 1 true),false⟩]

#guard
  let call := "f((type_row){.x = value,}" ++ String.join (List.replicate 8192 ", value") ++ ")"
  ((C.Scalar.Lexer.tokenize call).bind C.Storage.Parser.expression).any fun
    | (.invoke _ (.cons (.initializer _ [some "x"] _) _),[]) => true
    | _ => false

def ProgramTests.transfers : IO Unit := do
  IO.ofExcept test
  let ids := List.range 131072
  let rows := ByteRanges.guardRows (fun i => i == 1 || i == 3) ids
  unless rows[0]? == some (0,[1,3]) && rows[1]? == some (1,ids.drop 2) && rows[2]? == some (2,[3]) do
    throw (IO.userError "wide host guards lost an overlapping writer or reordered its peers")
  let inputs := ids.map fun i => (⟨.u64,s!"x{i}",false⟩ : C.Scalar.Variable)
  let result : C.Scalar.Tokens := [.symbol "&",.name "out",.symbol ")"]
  let args := inputs.foldr (fun v rest => .name v.name :: .symbol "," :: rest) result
  unless C.Scalar.Parser.arguments inputs args == some (inputs,result) do
    throw (IO.userError "wide scalar export lost an input or consumed its staged result")
  let words := String.join (inputs.map fun v => s!"uint64_t {v.name}, ")
  unless wideSignature words do throw (IO.userError "lost the wide view signature or split a byte span")
  let provider (ps xs len : String) :=
    C.Views.Foreign.Parser.read ("static inline bool fetch(" ++ ps ++
      "const vv_bytes a, const vv_bytes b, uint64_t *restrict dst) { uint64_t stage;" ++
      "bool ok = provider(" ++ xs ++ "a.data, " ++ len ++ ", b.data, b.len, &stage);" ++
      "if (!ok) return false; *dst = stage; return true; }")
  let args := String.join (inputs.map fun v => s!"{v.name}, ")
  let pairs := inputs.map fun v => s!"const uint64_t *p{v.name}, size_t n{v.name}, "
  let decls := inputs.map fun v => "vv_slice " ++ v.name ++ " = { p" ++ v.name ++ ", n" ++ v.name ++ " };"
  let typed := "bool entry(uint64_t first, " ++ String.join pairs ++ "uint64_t *dst) {" ++
    String.join decls ++ "bool stage; if (!worker(first, " ++ args ++ "&stage)) return false;" ++
    "*dst = stage; return true; }"
  let some w := C.Objects.Public.Parser.parse [] typed | throw (IO.userError "lost typed export")
  unless w.slices == List.range' 1 inputs.length && w.flags == [inputs.length+1] do
    throw (IO.userError "moved a slice or Boolean stage past another argument")
  let some h := provider words args "a.len" | throw (IO.userError "lost a wide borrowed provider")
  let dst := inputs.length + 2
  unless h.body.operands == (List.range dst).map some ++ [none] && h.body.success == [(dst,dst)] do
    throw (IO.userError "misplaced a borrowed operand or its staged result")
  if (provider "" "" "b.len").isSome then
    throw (IO.userError "combined a data pointer with another descriptor's length")
  -- Both callers pass a shared vector through a capacity read and
  -- later reuse the original descriptor to access owned elements.
  for (file,name) in [("bench/boxed-slice/trace.vive","boxed_round_trip"),
                       ("bench/vector-retain/probe.vive","vector_trace")] do
    let graph ← IO.ofExcept ((← Compiler.load file).reachable name)
    let c ← IO.ofExcept (Native.Transfers.certify graph name)
    unless (Native.Bounds.inspect c.lowering).sourceTables do
      throw (IO.userError s!"{name} lost an input needed by the native bounds proof")
  IO.println "Nested refusal, window guard elision, vector retention and descriptor transfer passed"
