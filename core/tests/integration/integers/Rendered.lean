-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.C.Scalar.Header.Counters
import Vive.C.Scalar.Header.Product
import Vive.C.Scalar.Shared.Program
import Vive.C.Scalar.Interpret
import Vive.C.Scalar.Worker
import Vive.Compiler.Optimization.WordDecisions
import Vive.Compiler.Rendered.Groups
import Vive.Core.Native.ScalarC
import Vive.Core.Native.ScalarC.Emission

open Vive.Core Native
open Vive.C.Scalar

private def addr : Address
  | .deref (.name "a0") => 0
  | .deref (.name "a1") => 1
  | .deref (.name "a2") => 2
  | _ => 3

private def exercise (text : String) (t : CType) (x y : Int) (dst : Nat) (expected : Int) : IO Unit := do
  let store : Store := fun i => ([some x,some y,none][i]?).map fun v => ⟨t,v,true⟩
  let some exit := execText text addr store | throw (IO.userError "undefined C execution")
  unless (exit.store dst).bind Cell.contents == some expected do
    throw (IO.userError s!"unexpected store after {text}")

private def worker (image : ScalarC.Image p name symbol u rules) (x y : Int) (value : Option Int) : IO Unit := do
  let w := image.definition.worker
  let address := fun place => (w.vars.map Variable.place).idxOf place
  let store : Store := fun i => (w.vars[i]?).map fun v => ⟨v.ty,[x,y,73][i]?,true⟩
  let .returned ok final := runWorker image.definition.text address w.blocks.length store
    | throw (IO.userError s!"{name} failed to return")
  unless ok == value.isSome && (final 2).bind Cell.contents == some (value.getD 73) do
    throw (IO.userError s!"{name} gave an unexpected C result for {x} and {y}")

private def readImage (path name : String) : IO (CheckedProc × Worker × String) := do
  let source ← Vive.Compiler.load path
  let (graph,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Lowering.prepare graph name "" false)
  match ← IO.ofExcept (Vive.Compiler.Rendered.verify graph l name) with
  | .direct v => return (v.image.proc,v.image.definition.worker,v.image.definition.text)
  | .optimized v => return (v.chain.image.proc,v.chain.image.definition.worker,v.chain.image.definition.text)

-- One-past-the-end must take the refusal before indexing the static table.
private def tableCase : IO Unit := do
  let (proc,_,text) ← readImage "std/sha512_rounds.vive" "sha512_constant"
  let run := fun code n => runWorker code addr 2 (fun _ => some ⟨.u64,some n,true⟩)
  let .returned true first := run text 0 | throw (IO.userError "missing first round constant")
  unless (first 0).bind Cell.contents == some 0x428a2f98d728ae22 do throw (IO.userError "incorrect table value")
  let .returned false rejected := run text 80 | throw (IO.userError "expected table refusal")
  unless (rejected 0).bind Cell.contents == some 80 do throw (IO.userError "changed index on refusal")
  let wrong := text.replace " < " " <= "
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "expected a valid worker definition")
  let definitions := List.replicate 131072 "" ++ [wrong,text]
  unless (Worker.locate parsed.name definitions).map (·.text) == some wrong do
    throw (IO.userError "skipped the first complete worker definition")
  if (ScalarC.Workers.certify proc parsed).isOk then throw (IO.userError "validated an unsafe subscript")
  let .undefined := run wrong 80 | throw (IO.userError "expected out-of-bounds access")

private def widthCase : IO Unit := do
  let (_,w,text) ← readImage "spec/examples/private-call-graph.vive" "ebml_width"
  let address := fun place => (w.vars.map Variable.place).idxOf place
  let run := fun fuel (limit : Int) => runWorker text address fuel
    (fun i => some ⟨.u64,[1,limit,0,0][i]?,true⟩)
  let .running _ := run 12 8 | throw (IO.userError "expected another iteration")
  let .returned true store := run 50 8 | throw (IO.userError "expected a valid width")
  unless (store 2).bind Cell.contents == some 1 && (store 3).bind Cell.contents == some 8 do
    throw (IO.userError "incorrect EBML marker or width")
  let .returned false _ := run 50 7 | throw (IO.userError "expected width refusal")

private def certifiedCase (path name : String) (cases_ : List (Int × Int × Option Int)) : IO Unit := do
  let source ← Vive.Compiler.load path
  let (graph,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Lowering.prepare graph name "" false)
  let proof ← IO.ofExcept (Vive.Compiler.Rendered.verify graph l name)
  for (x,y,out) in cases_ do
    match proof with
    | .direct v => worker v.image x y out
    | .optimized v => worker v.chain.image x y out

private def divisionCase : IO Unit := do
  let (proc,w,text) ← readImage "bench/word-division/divide.vive" "divide"
  let run := fun code (den mode part : Int) =>
    runWorker code w.address w.blocks.length (w.storage [17,den,mode,part])
  for (den,mode,part,value) in [(3,2,0,5),(3,2,1,2),(0,3,1,19),(3,4,1,5),(3,5,0,17)] do
    let .returned true final := run text den mode part | throw (IO.userError "expected division to return")
    unless (final 4).bind Cell.contents == some value do throw (IO.userError "incorrect aliased or constant division")
  let wrong := text.replace "d != 0" "d == 0"
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "expected a valid worker definition")
  if (ScalarC.Workers.certify proc parsed).isOk then throw (IO.userError "validated division by zero")
  let .undefined := run wrong 0 0 0 | throw (IO.userError "expected undefined division")

private def selectionCase : IO Unit := do
  let header ← IO.FS.readFile "runtime/vive_words.h"
  let (_,w,workerText) ← readImage "bench/deque-range/resident/workload.vive" "bounds"
  for p in [Header.Profile.mk false false false,⟨true,false,false⟩,⟨true,true,true⟩] do
    let some linked := Header.Selection.inspect p header | throw (IO.userError "failed to inspect the runtime helpers")
    for (n,left,right) in [(6,0,6),(65536,16380,16388)] do
      let helpers := linked.library.link fun _ => true
      let .returned true store := runWorker workerText w.address w.blocks.length (w.storage [n,3]) helpers
        | throw (IO.userError "expected linked bounds to return")
      unless (store 2).bind Cell.contents == some left && (store 3).bind Cell.contents == some right do
        throw (IO.userError "incorrect extrema in the linked worker")
  let swapped := header.replace "uint32_t yes, uint32_t no" "uint32_t no, uint32_t yes"
  if (Header.Selection.inspect {} swapped).isSome then throw (IO.userError "validated swapped narrow alternatives")
  let some eager := Parser.parseExpr "vv_select32(1, 0, missing)" | throw (IO.userError "missing narrow choice")
  if (eager.eval (fun _ => none)).isSome then throw (IO.userError "skipped an uninitialized alternative")
  let wrong := header.replace "return __builtin_elementwise_min" "return __builtin_elementwise_max"
  if (Header.Selection.inspect ⟨true,true,true⟩ wrong).isSome then throw (IO.userError "validated incorrect lane minimum")
  let (_,record,text) ← readImage "bench/slice-chunk-by/trace.vive" "record"
  let run := fun xs => runWorker text record.address record.blocks.length (record.storage xs)
  let .returned true dest := run [1,1,42,0] | throw (IO.userError "expected select to return")
  unless (dest 3).bind Cell.contents == some 42 do throw (IO.userError "incorrect selected event")
  let .undefined := run [1,1,42] | throw (IO.userError "expected a read of the unchosen uninitialized argument")

-- The alternate edge still enters the high assignment directly.
private def literalCase : IO Unit := do
  let path := "bench/optimizer/literal-branches/branches.vive"
  certifiedCase path "combined" [(0,1,some 222),(42,0,some 111),(0,42,some 111)]
  let (q,w,text) ← readImage path "joined"
  for (x,y,bypass,expected) in [(0,1,0,7),(0,0,0,2^63+7),(0,1,1,2^63+7)] do
    let .returned true dest := runWorker text w.address w.blocks.length (w.storage [x,y,bypass])
      | throw (IO.userError "expected the literal branch to return")
    unless (dest 3).bind Cell.contents == some expected do throw (IO.userError "incorrect selected literal")
  let wrong := text.replace " ^ ((UINT64_C(0) -" " | ((UINT64_C(0) -"
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "missing altered literal branch")
  if (ScalarC.Workers.certify q parsed).isOk then throw (IO.userError "validated an altered selection mask")

private def productCase : IO Unit := do
  let header ← IO.FS.readFile "runtime/vive_words.h"
  let (_,w,text) ← readImage "std/owned_hash_map.vive" "hm_word_home"
  let maxWord : Int := 2^64-1
  let .returned true out := runWorker text w.address w.blocks.length (w.storage [maxWord-1,maxWord])
    | throw (IO.userError "expected home bucket computation to return")
  for (wide,shift,altered) in [(true,"full >> 64","full >> 63"),(false,"carry >> 32","carry >> 31")] do
    let some linked := Header.Product.inspect wide header | throw (IO.userError "failed to inspect word product")
    let some (hi,lo) := linked.fn.apply maxWord.toNat.toUInt64 maxWord.toNat.toUInt64
      | throw (IO.userError "undefined product")
    unless (out 2).bind Cell.contents == some hi.val && hi.val == maxWord-1 && lo.val == 1 do
      throw (IO.userError "incorrect high or low product field")
    if (Header.Product.inspect wide (header.replace shift altered)).isSome then
      throw (IO.userError "validated a misaligned product field")
  let (square,_,text) ← readImage "../surface/spec/examples/tasks.vive" "square"
  let wrong := text.replace ").lo" ").hi"
  if wrong == text then throw (IO.userError "missing low product field")
  let some swapped := Parser.parseWorker wrong | throw (IO.userError "missing altered square")
  if (ScalarC.Workers.certify square swapped).isOk then throw (IO.userError "validated swapped product fields")

private def resultTable : IO Unit := do
  let offsets : List (Nat × Nat × Nat) := [(0,0,0),(1,1,8),(3,2,5),(4,3,1),(5,1,4),(9,2,6)]
  let linear := (List.range 8).map (fun i => (i,i,i))
  let spaced := (List.range 8).map (fun i => (7*i,i%3,i+1))
  let cases := [(8,spaced,some (1,0)),(40,offsets,none),(1,offsets,some (11,48)),(2^64-10,offsets,some (5,14)),(0,linear,none)]
  for (base,offsets,otherwise?) in cases do
    let rows := offsets.map fun (k,x,y) => (base+k,x,y)
    let arms := rows.map fun (k,x,y) => s!"    {k} => return {x}, {y}\n"
    let fallback := otherwise?.elim "fail" fun (x,y) => s!"return {x}, {y}"
    let source ← IO.ofExcept (Vive.Compiler.fromSource
      ("pub fn decoder(key:word) -> x y:word\n  match key\n" ++ String.join arms ++ s!"    _ => {fallback}\n"))
    let (g,_) ← IO.ofExcept (source.prepareRoots "decoder")
    let l ← IO.ofExcept (Lowering.prepare g "decoder" "" false)
    let some mode := Vive.Compiler.Rendered.Groups.Mode.fused? l.graph | throw (IO.userError "expected a packed decoder")
    let checked ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify g l "decoder" mode)
    let symbol := l.toModule.symbol "decoder"
    let store := checked.chain.image.root.worker.storage
    let keys := [0,2^64-1] ++ (List.range (offsets.getLast!.1+3)).map (fun i => (base-1+i) % 2^64)
    for key in keys do
      let found := (rows.find? (·.1 == key)).map Prod.snd <|> otherwise?
      let (x,y) := found.getD (72,73)
      let steps := if otherwise?.isSome then 3 else 10
      let .returned ok dest := Shared.call checked.unit.definitions symbol steps (store [key,72,73])
        | throw (IO.userError s!"missing packed result for {key}")
      unless ok == found.isSome && (dest 1).bind Cell.contents == some (Int.ofNat x) && (dest 2).bind Cell.contents == some (Int.ofNat y) do
        throw (IO.userError s!"incorrect result for {key}")
    let change := if base == 0 then (" * row"," + row")
      else if otherwise?.isSome then ("vv_word_min","vv_word_max")
      else ("row = row - UINT64_C(1)","row = row + UINT64_C(1)")
    for (before,after) in [change,("return true;", "return false;")] do
      let wrong := checked.unit.definitions.map (·.replace before after)
      if (Vive.Compiler.Rendered.Groups.compose g l.graph "decoder" symbol {checked.unit with definitions := wrong} mode).isOk then
        throw (IO.userError "a changed decoder received a certificate")

private def sharedResultTail : IO Unit := do
  for privateWrites in [false,true] do
    let tests := (List.range 8).reverse.map fun i =>
      let arm := if privateWrites then s!"  set x {i}\n" else ""
      let miss := if i == 7 then "miss" else s!"test{i+1}"
      s!"test{i}:\n  eq key {i} -> hit{i} {miss}\nhit{i}:\n{arm}  jump shared\n"
    let init := if privateWrites then "" else "  set x 1\n"
    let text := "pub proc decoder in key:word x?:word y?:word ok = x y err =\n  jump test0\n" ++
      String.join tests ++ s!"shared:\n{init}  set y 17\n  return ok\nmiss:\n  return err\nend\n"
    let g ← IO.ofExcept (Vive.Compiler.fromSource text)
    let some q := g.findProc? "decoder" | throw (IO.userError "missing shared-tail decoder")
    let widths := (ResultTables.plan q).fold (fun out _ s => s.table.fields.length :: out) []
    unless widths == (if privateWrites then [1] else []) do
      throw (IO.userError "the shared assignments must stay in the continuation")
  let tests := (List.range 6).map fun i =>
    s!"test{i}:\n  eq key {i} -> arm{i % 2} test{i+1}\n"
  let text := "pub proc grouped in key:word bypass:word x?:word ok = x err =\n  eq bypass 1 -> arm1 test0\n" ++ String.join tests ++
    "test6:\n  return err\narm0:\n  set x 7\n  return ok\narm1:\n  set x 2\n  return ok\nend\n"
  let g ← IO.ofExcept (Vive.Compiler.fromSource text)
  let l ← IO.ofExcept (Lowering.prepare g "grouped" "" false)
  let some mode := Vive.Compiler.Rendered.Groups.Mode.fused? l.graph | throw (IO.userError "expected grouped results")
  let checked ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify g l "grouped" mode)
  let store := checked.chain.image.root.worker.storage [0,1,73]
  let .returned true dest := Shared.call checked.unit.definitions (l.toModule.symbol "grouped") 3 store
    | throw (IO.userError "missing independently reached arm")
  unless (dest 2).bind Cell.contents == some 2 do throw (IO.userError "lost the shared assignment")

private def pairedCase : IO Unit := do
  let name := "from_full_product"
  let source ← Vive.Compiler.load "tests/integration/integers/wide-boundary.vive"
  let (g,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Lowering.prepare g name "" false)
  let checked ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify g l name .paired)
  let symbol := l.toModule.symbol name
  let store := checked.chain.image.root.worker.storage
  let run := fun x => Shared.call checked.unit.definitions symbol 20 (store [x,2,17])
  let .returned true out := run (2^63-1) | throw (IO.userError "expected the product to fit")
  unless (out 2).bind Cell.contents == some (2^64-2) do throw (IO.userError "incorrect low product")
  let .returned false old := run (2^63) | throw (IO.userError "expected the product to overflow")
  unless (old 2).bind Cell.contents == some 17 do throw (IO.userError "published a truncated product")
  let wrong := checked.unit.definitions.map (·.replace "= product.hi;" "= product.lo;")
  if (Vive.Compiler.Rendered.Groups.compose g l.graph name symbol {checked.unit with definitions := wrong} .paired).isOk then
    throw (IO.userError "validated an altered product field")

private def forwardingGuard : IO Unit := do
  let files ← Vive.Source.load "../examples/stdlib/bytes.vive"
  let raw ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let (graph,_) ← IO.ofExcept (raw.prepareRoots "run")
  let l ← IO.ofExcept (Lowering.prepare graph "run" "" false)
  let .ok (n,_) := Vive.Compiler.Optimization.WordDecisions.certify l "run"
    | throw (IO.userError "unproved byte range guard")
  if n == 0 then throw (IO.userError "failed to use the caller’s constant fill value")

private def specializedCase : IO Unit := do
  let compile := fun (actual : String) => do
    let text := "places: word\nfn spend(mode, edit n)\n  guard mode == 0\n  while 0 < n\n    n -%= 1\n" ++
      "pub fn outer(edit n, mode)\n  guard mode == 1\n  spend(" ++ actual ++ ", edit n)?\n"
    let raw ← Vive.Compiler.fromSource text
    let (g,_) ← raw.prepareRoots "outer"
    -- Keep the branch in the worker so the interval checker must justify it.
    let l ← Lowering.prepare g "outer" "" false (options := { contexts := false })
    let verified ← Vive.Compiler.Rendered.Groups.verify g l "outer"
    return (g,l,verified.unit,verified.chain.image.root.worker)
  let run := fun (l : Lowering) (u : Vive.C.TranslationUnit) (w : Worker) =>
    Program.invoke u.definitions (l.toModule.symbol "outer") 30 (w.storage [4,1])
  let (_,l₀,u₀,w₀) ← IO.ofExcept (compile "0")
  let (g,l,u,w) ← IO.ofExcept (compile "mode")
  let .returned true a := run l₀ u₀ w₀ | throw (IO.userError "expected zero mode to run the loop")
  let .returned false b := run l u w | throw (IO.userError "expected mode one to refuse")
  unless (a 0).bind Cell.contents == some 0 && (b 0).bind Cell.contents == some 4 do
    throw (IO.userError "wrong loop effect after specializing the helper")
  let audit := Vive.Compiler.Optimization.WordDecisions.certify
  let .ok (n,_) := audit l "outer" | throw (IO.userError "unproved specialized branch")
  let stale := l.workerFrames.map fun f =>
    match l₀.workerFrames.find? (·.proc.decl.name == f.proc.decl.name) with
    | none => f
    | some old => {f with wordDecisions := old.wordDecisions}
  if n == 0 then throw (IO.userError "missing fixed comparison in the guarded helper")
  if (audit {l with workerFrames := stale} "outer").isOk then
    throw (IO.userError "accepted word decisions from a different caller")
  let sym := l.toModule.symbol "spend"
  let selected := fun d => (Parser.parseWorker d).any (·.name == sym)
  let some stale := u₀.definitions.find? selected | throw (IO.userError "missing helper")
  let wrong := {u with definitions := u.definitions.map fun d => if selected d then stale else d}
  if (Vive.Compiler.Rendered.Groups.compose g l.graph "outer" (l.toModule.symbol "outer") wrong).isOk then
    throw (IO.userError "accepted a helper specialized for a different caller")

private def earlyExit : IO Unit := do
  let program := "pub fn short [trap](n:word):word\n" ++
    "  seen := 0\n  for i in 0..n\n    seen += 1\n    if i == 2 break\n  return seen\n"
  let raw ← IO.ofExcept (Vive.Compiler.fromSource program)
  let (g,_) ← IO.ofExcept (raw.prepareRoots "short")
  let l ← IO.ofExcept (Lowering.prepare g "short" "" false)
  let .ok (1,.unrestricted) := Vive.Compiler.Optimization.WordDecisions.certify l "short" |
    throw (IO.userError "unproved increment before the loop's early exit")

private def gcdCase : IO Unit := do
  let (_,w,text) ← readImage "std/rational.vive" "word_gcd"
  let cases : List (Int × Int × Int) := [
    (0,0,0), (0,13,13), (2^63,2^63,2^63), (2^63,3*2^60,2^60), (192,80,16),
    (48,72,24), (7540113804746346429,12200160415121876738,1)]
  for (x,y,expected) in cases do
    for (a,b) in [(x,y),(y,x)] do
      let .returned true out := runWorker text w.address 2048 (w.storage [a,b])
        | throw (IO.userError "expected GCD to return")
      unless (out 2).bind Cell.contents == some expected do throw (IO.userError s!"incorrect GCD of {a} and {b}")

private def groupCase : IO Unit := do
  let path := "std/rational.vive"
  let name := "word_fraction"
  let source ← Vive.Compiler.load path
  let (g,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Lowering.prepare g name "" false)
  let checked ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify g l name)
  let w := checked.chain.image.root.worker
  let symbol := l.toModule.symbol name
  let run := fun den => Shared.call checked.unit.definitions symbol 100 (w.storage [24,den,111,222])
  let .returned true out := run 18 | throw (IO.userError "expected fraction to return")
  unless (out 2).bind Cell.contents == some 4 && (out 3).bind Cell.contents == some 3 do
    throw (IO.userError "incorrect fraction after GCD call")
  let .returned false old := run 0 | throw (IO.userError "expected fraction to refuse")
  unless (old 2).bind Cell.contents == some 111 && (old 3).bind Cell.contents == some 222 do
    throw (IO.userError "fraction wrote outputs on refusal")
  let wrong := checked.unit.definitions.map (·.replace "(a0, a1, &" "(a0, a0, &")
  if (Vive.Compiler.Rendered.Groups.compose g l.graph name symbol {checked.unit with definitions := wrong}).isOk then
    throw (IO.userError "validated a call with the wrong second value")

  let source ← Vive.Compiler.load "spec/examples/borrowed-rust-boundaries.vive"
  let (g,_) ← IO.ofExcept (source.prepareRoots "recursive")
  let l ← IO.ofExcept (Lowering.prepare g "recursive" "" false)
  let checked ← IO.ofExcept (Vive.Compiler.Rendered.Groups.verify g l "recursive")
  let run := fun fuel => Shared.call checked.unit.definitions (l.toModule.symbol "recursive") fuel
    (checked.chain.image.root.worker.storage [9])
  let .running _ frame cur stack := run 20 | throw (IO.userError "expected a pending recursive call")
  unless stack.length > 1 && frame.slot 0 == 0 && stack.all (fun s => s.frame.slot 0 == 0) do
    throw (IO.userError "lost the original address in a recursive borrow")
  unless ((cur.store 0).bind Cell.contents).any (· < 9) do
    throw (IO.userError "nested decrement is missing from the caller's cell")
  let .returned true out := run 100 | throw (IO.userError "expected recursive return")
  unless (out 0).bind Cell.contents == some 0 do throw (IO.userError "lost the recursively updated object")

private def countCase : IO Unit := do
  let header ← IO.FS.readFile "runtime/vive_words.h"
  let (proc,w,text) ← readImage "std/word_byte_lanes.vive" "word_byte_matching_lane"
  for profile in [Header.Counters.Profile.mk false false, ⟨true,true⟩] do
    let some calls := Header.Counters.inspect profile header | throw (IO.userError "failed to inspect count helpers")
    let helpers := calls.library.link .specified 64
    for (mask,rev,expected) in [(0,0,8),(0,1,18446744073709551615),(1,0,7),(2^63,1,0),
                                (0x0000800000008000,0,2),(0x0000800000008000,1,6)] do
      let .returned true store := runWorker text w.address w.blocks.length (w.storage [mask,rev]) helpers
        | throw (IO.userError "expected the lane lookup to return")
      unless (store 2).bind Cell.contents == some expected do throw (IO.userError "incorrect matching lane")
  let wrong := text.replace "vv_ctz64" "vv_clz64"
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "expected a valid worker definition")
  if (ScalarC.Workers.certify proc parsed).isOk then throw (IO.userError "validated a reversed bit scan")
  if (Header.Counters.inspect ⟨false,false⟩ (header.replace "word >>= 1;" "word <<= 1;")).isSome then
    throw (IO.userError "validated an incorrect portable shift")

-- Averaging within each byte rounds up in both helper bodies.
private def packedCase : IO Unit := do
  let text := "places: word\npub fn run a b -> value\n  value = lane.avg_up(a,b,8)\n"
  let graph ← IO.ofExcept (Vive.Compiler.fromSource text)
  let l ← IO.ofExcept (Lowering.prepare graph "run" "packed_" false)
  let unit ← IO.ofExcept l.render
  let inspect := ScalarC.inspectBody l.graph "run" (l.toModule.symbol "run")
  worker (← IO.ofExcept (inspect unit)) 0xff03 0xfe02 (some 0xff03)
  for (before,after) in [("_lane_avg_up_8(","_lane_avg_down_8("),("z = (x | y)","z = (x & y)"),
      ("b >> (i * 8)","b >> 8")] do
    let declarations := unit.declarations.map (·.replace before after)
    if (inspect {unit with declarations}).isOk then
      throw (IO.userError s!"validated a lane average after changing {before} to {after}")

private def signExtendCase : IO Unit := do
  let name := "word_sign_extend"
  let source ← Vive.Compiler.load "std/signed_arithmetic.vive"
  let (graph,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Lowering.prepare graph name "signed_" false)
  let unit ← IO.ofExcept l.render
  let inspect := ScalarC.inspectBody l.graph name (l.toModule.symbol name)
  let img ← IO.ofExcept (inspect unit)
  worker img 0x180 8 (some (2^64-128))
  worker img (2^63) 64 (some (2^63))
  worker img (2^63) 0 (some 0)
  worker img 3 65 none
  for (before,after) in [("ashr64","other_ashr64"), ("value >> k","value >> 1"), ("return -1 -","return 0 -")] do
    let declarations := unit.declarations.map (·.replace before after)
    if (inspect {unit with declarations}).isOk then
      throw (IO.userError s!"accepted a shifted result after changing {before} to {after}")

private def popcountCase : IO Unit := do
  let source := "std/bit_count.vive"
  let run := fun (w : Worker) (text : String) (x : Int) =>
    runWorker text w.address w.blocks.length (w.storage [x])
  let (_,w,text) ← readImage source "bits_count_ones32"
  for (x,n) in [(2^64-1,32),(2^63,0),(0xfedcba9876543210,12)] do
    let .returned true out := run w text x | throw (IO.userError "low-word popcount failed")
    unless (out 1).bind Cell.contents == some n do throw (IO.userError "incorrect low-word popcount")
  let (q,_,full) ← readImage source "bits_count_ones"
  -- This version observes the highest byte of the product.
  let some dst := q.code.toList.findSome? (fun | .step (.bin .mul i ..) .. => some i | _ => none)
    | throw (IO.userError "expected the final byte sum")
  let wrong := full.replace s!"uint64_t s{dst};" s!"uint32_t s{dst};"
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "expected a valid worker definition")
  let .returned true out := run parsed wrong (2^64-1) | throw (IO.userError "expected a defined truncated return")
  unless (out 1).bind Cell.contents == some 0 do throw (IO.userError "expected a lost high byte")
  if (ScalarC.certifyBody q parsed).isOk then throw (IO.userError "validated a truncated full-word popcount")

private def sumCase : IO Unit := do
  let (_,w,text) ← readImage "../surface/spec/examples/sum.vive" "sum_to"
  for n in List.range 22 do
    let .returned ok out := runWorker text w.address (w.blocks.length * (n+2)) (w.storage [n])
      | throw (IO.userError "expected the triangular sum to return")
    let result := (out 1).bind Cell.contents
    if n ≤ 20 then
      unless ok && result == some (n*(n+1)/2 : Int) do throw (IO.userError "incorrect triangular sum")
    else if ok then throw (IO.userError "expected the input bound to refuse")

-- The counter can be reset on every lap, making termination depend on
-- its input mask. Check both physical and projected control graphs.
private def loopCase : IO Unit := do
  let (q,w,text) ← readImage "bench/structured-loops/rounds.vive" "progress"
  let some physical := Parser.parsePhysical text | throw (IO.userError "missing loop worker")
  for graph in [physical,w] do
    let apply := fun (x : Int) => graph.run graph.address 400 ⟨graph.entry,graph.storage [x]⟩
    let .running _ := apply 0 | throw (IO.userError "loop left the resetting lap")
    let .returned true out := apply (2^64-1) | throw (IO.userError "loop failed to return")
    unless (out 1).bind Cell.contents == some 23 do throw (IO.userError "incorrect result after the final lap")
  let wrong := text.replace "L11: goto L2;" "L11: goto L12;"
  let some parsed := Parser.parseWorker wrong | throw (IO.userError "missing mutated loop worker")
  if (ScalarC.Workers.certify q parsed).isOk then throw (IO.userError "validated an early loop exit")

def main : IO Unit := do
  exercise "*a0 = UINT32_MAX + 1; goto L1;" .u64 9 0 0 0
  exercise "*a0 = UINT64_MAX >> 63; goto L1;" .u64 9 0 0 1
  loopCase
  signExtendCase
  packedCase
  popcountCase
  sumCase
  countCase
  gcdCase
  groupCase
  specializedCase
  forwardingGuard
  earlyExit
  selectionCase
  literalCase
  productCase
  pairedCase
  resultTable
  sharedResultTail
  divisionCase
  let path := "../surface/spec/examples/checked-division.vive"
  certifiedCase path "quotient" [(23,4,some 5),(1,0,none)]
  certifiedCase path "remainder" [(23,4,some 3),(1,0,none)]
  certifiedCase "tests/integration/integers/kernels.vive" "last_chunk_start" [(8,3,some 5),(2,3,none)]
  certifiedCase "std/checked_word.vive" "word_shift_left_exact" [(1,63,some (2^63)),(1,64,none),(2,63,none)]
  tableCase
  widthCase
  let files ← Vive.Source.loadRoots ["tests/integration/integers/kernels.vive",
    "tests/integration/integers/strided-bitmap.vive"]
  let graph ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let types := Typing.Family.prepare graph "update"
  let mut sites := 0
  let mut workers := 0
  for q in graph.procs do
    -- A method gets its body when a concrete caller selects an implementation.
    if q.decl.isMethod || !q.decl.params.isEmpty then continue
    let (reachable,_) ← IO.ofExcept (graph.prepareRoots q.decl.name)
    let l ← IO.ofExcept (Lowering.prepare reachable q.decl.name "" false)
    if ["update","wrapping","signed_less","flags_differ","unsigned","quotient","remainder","shift","magnitude",
      "negative","same_on_overflow"].contains q.decl.name then
      let v ← IO.ofExcept (ScalarC.verify graph l q.decl.name types.select)
      workers := workers + 1
      if q.decl.name == "update" then
        worker v.image 34 (-40) (some (-6))
        worker v.image 100 1 none
        let wrong := v.image.definition.text.replace "return false;" "return true;"
        let some parsed := Parser.parseWorker wrong | throw (IO.userError "expected a valid worker definition")
        if (ScalarC.Workers.certify v.image.proc parsed).isOk then
          throw (IO.userError "validated a worker with an incorrect refusal exit")
      if q.decl.name == "signed_less" then
        worker v.image (-32768) 32767 (some 1)
        worker v.image 32767 (-32768) (some 0)
      if q.decl.name == "flags_differ" then
        worker v.image 1 1 (some 0)
        worker v.image 0 1 (some 1)
      if q.decl.name == "wrapping" then
        worker v.image 65535 65535 (some 1)
        let wrong := v.image.definition.text.replace "(uint32_t)" ""
        let some parsed := Parser.parseWorker wrong | throw (IO.userError "missing narrow multiply")
        if (ScalarC.Workers.certify v.image.proc parsed).isOk then
          throw (IO.userError "validated a wrapping multiply with signed integer promotions")
      if q.decl.name == "same_on_overflow" then worker v.image 125 3 (some 125)
    for frame in l.workerFrames do
      let e := l.emitter frame
      if e.proc.decl.name != q.decl.name then continue
      for (i,pc) in ← IO.ofExcept e.proc.reachable do
        let .step (.scalar dst (.integer op x y)) yes no := i | continue
        if !op.fn.checked then continue
        let some c := ScalarC.inspect? e pc dst op x y yes no
          | throw (IO.userError s!"failed to validate {q.decl.name}:{pc}")
        sites := sites + 1
        if q.decl.name == "same_on_overflow" then
          exercise c.text (.fixed op.src) 125 2 0 127
          exercise c.text (.fixed op.src) 125 3 0 125
        if q.decl.name == "remainder" then
          exercise c.text .i64 (-2^63) (-1) 2 0
        if q.decl.name == "quotient" then
          let wrong := c.text.replace "&&" "||"
          let some parsed := Parser.parseFragment wrong | throw (IO.userError "expected a valid C fragment")
          if (ScalarC.certify? (ScalarC.homes e) op x y dst (Vive.C.label yes) (Vive.C.label no) (some parsed)).isSome then
            throw (IO.userError "validated an incorrect refusal condition")
  IO.println s!"Validated {sites} rendered checked integer statements and {workers} complete workers."
