-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import Vive.Compiler.Entries
import Vive.Compiler.Coverage.Views
import Vive.C.RuntimeHeader
import Vive.Core.Native.ObjectC.Machine.Literals
import Vive.Compiler.Rendered.Objects
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.Compiler.Rendered.ObjectCopies
import ViveProofs.Renderer.Views
import ViveProofs.Exports.BytePrefix

/-! Check emitted view workers and the runtime helpers they call. -/

open ViveProofs.Renderer.Views Vive.Compiler.Rendered Vive.Core

private def request (value : Bool) : Request :=
  {symbol := "vive_bytes", options := {valueRoots := if value then ["vive_bytes"] else []}}

run_cmd do
  let files ← Vive.Source.load "../../core/std/byte_io.vive"
  let origin ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let file := files.texts.head!.1
  let root ← IO.ofExcept (Vive.Compiler.Entries.inFile origin file "byte_prefix_word"
    (Vive.Compiler.Entries.published files file))
  let (graph,_) ← IO.ofExcept (origin.prepareRoots root)
  for style in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request style) graph root origin)
    let some _ := ViveProofs.Libraries.Authored.ByteFields.Prefix.check? graph a.original
      | throwError "incorrect padded prefix in the exported worker"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "domain Small = 0..=3\npub fn pick(src:bytes, i:Small, enabled:bool):bool => enabled && src[i] == 0")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "pick")
  let r := request false
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect r graph "pick" src)
  let u := a.product.unit
  let definitions := u.definitions.map (·.replace "UINT64_C(3)" "UINT64_C(4)")
  if (Views.emission r graph "pick" (.ok {a.product with unit := {u with definitions}})).isOk then
    throwError "accepted a widened input interval"
  let bytes : Array UInt8 := #[0,17,0,19,0]
  let heap := #[ByteArray.mk bytes,ByteArray.mk (Array.replicate 8 123)]
  for big in [false,true] do
    for (i,flag) in [(0,1),(0,0),(1,1),(4,1),(4,0)] do
      let h : ABI.Caller := ⟨fun j => if j == 0 then 16 else 32,[.view ⟨some ⟨0,0⟩,5⟩,.word i,.word flag],fun _ => some ⟨1,0⟩,big⟩
      let .returned (.flag ok) out := ABI.call u.definitions a.header.wrapper .specified 16 h heap
        | throwError "missing byte comparison"
      let expected : Array UInt8 := if i == 4 then Array.replicate 8 123 else
        (Array.replicate 8 0).set! (if big then 7 else 0) (if i == 0 && flag == 1 then 1 else 0)
      unless ok == (i != 4) && out[1]!.data == expected do throwError "wrong bounded result bytes"

  let definitions := a.product.unit.definitions.map (·.replace "bool x3;" "uint64_t x3;")
  let changed := {a.product with unit := {a.product.unit with definitions}}
  let e ← IO.ofExcept (Views.emission r graph "pick" (.ok changed))
  let candidate := Candidate.from (Thunk.mk fun _ => (r.prepare graph "pick").map (·.lowering))
  if (Views.inspect e candidate).isOk then
    throwError "accepted a word stage for a Boolean worker output"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "domain Word = word
pub fn shift(edit dst:mutbytes, a:Word, count:Word):Word
  dst[0]? = 42
  x:Word := a << count
  return x | Word(3)")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "shift")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "shift" src)
  let u := a.product.unit
  for (before,after_) in [(" >= 64)"," >= 65)"),("__builtin_mul_overflow","__builtin_add_overflow"),(" | "," & ")] do
    let definitions := u.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup a.graph "shift" a.header.wrapper.target {u with definitions}).isOk then
      throwError "accepted different checked arithmetic at {before}"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub domain Word = word
pub fn read(src:bytes, index:word):Word = core(result)
  locals raw:word bit:range<0,1> value:Word
  bytes.load raw src index ?
  int.cast bit raw ?
  int.bits value bit
  move value result
  return ok
end")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "read")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "read" src)
  let u := a.product.unit
  for (before,after_) in [("UINT64_C(1)","UINT64_C(2)"),("(*a2) = s5;","(*a2) = a1;")] do
    let definitions := u.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup a.graph "read" a.header.wrapper.target {u with definitions}).isOk then
      throwError "accepted a different integer transfer at {before}"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn read(src:bytes, index:word):bool
  return i8.from_bits(src[index]?) < 0")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "read")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "read" src)
  let u := a.product.unit
  let definitions := u.definitions.map (·.replace "((int8_t)(s4))" "((uint8_t)(s4))")
  if (Native.ViewC.Group.readGroup a.graph "read" a.header.wrapper.target {u with definitions}).isOk then
    throwError "accepted an unsigned cast in a signed comparison"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn put(edit input:mutbytes, value:word):word
  input[0]? = 17
  next := i8.from_bits(u8(value)?)
  sum := (i8.from_bits(input[1]?) + next)?
  input[1]? = u8.from_bits(sum)
  return word.from_bits(sum)")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "put")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "put" src)
  let u := a.product.unit
  for (before,after_) in [("uint8_t value;","uint16_t value;"),("overflow(((int8_t)","overflow(((uint8_t)")] do
    let definitions := u.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup a.graph "put" a.header.wrapper.target {u with definitions}).isOk then
      throwError "accepted a different checked byte operation at {before}"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "domain Count = word
fn read(src:bytes, val i:Count):Count
  return Count(word(src[word(i)]?))
pub fn valid(src:bytes, val i:Count):bool
  value := read(src,i)?
  return value != 0")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "valid")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "valid" src)
  let unit := a.product.unit
  let read := Native.ViewC.Group.readGroup a.graph "valid" a.header.wrapper.target
  let definitions := unit.definitions.map (·.replace " != " " == ")
  if (read {unit with definitions}).isOk then throwError "accepted a different Boolean operation"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub domain At = 0..=1
pub record Header n:word valid:bool derive copy forget
pub variant Reply = Err | Good value:Header derive copy forget
pub fn pick(edit src:mutbytes, i:At):Reply
  src[0]? = 42
  value := src[i]?
  return Reply.Good(Header(value,true))
record Branch left right:Header derive copy forget
record Tree left right:Branch derive copy forget
pub fn field(edit src:mutbytes, i:At):Header
  reply := pick(edit src,i)?
  match reply
    Err => return Header(0,false)
    Good(value) =>
      branch := Branch(Header(0,false), value)
      tree := Tree(branch,branch)
      return tree.left.right")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "pick")
  let r := request false
  let u ← IO.ofExcept (r.emit src "pick")
  let header := Views.Snapshots.header graph "pick" r.symbol
  let read := fun unit => (header unit).bind fun e => Views.Snapshots.inspect e (r.candidate graph "pick")
  let _ ← IO.ofExcept (read u)
  let bare := {u with unit := {u.unit with definitions := u.unit.definitions.getLast?.toList}}
  let _ ← IO.ofExcept (header bare)
  if (read bare).isOk then throwError "missing snapshot worker"
  let old : ViveProofs.Renderer.Views.Snapshots.Cell := ⟨[.word 0],1⟩
  for i in [0,1,2] do
    let h : ABI.Caller := ⟨fun r => if r == 0 then 16 else 32,[.view ⟨some ⟨0,0⟩,1⟩,.word i],fun _ => some ⟨1,0⟩,false⟩
    let .returned ok out heap := ViveProofs.Renderer.Views.Snapshots.call u .specified 32 10 h (some old) #[ByteArray.mk #[17]]
      | throwError "missing snapshot response"
    let expected := if i == 0 then {old with fields := [.word 1,.fields [.word 42,.word 1]]} else old
    unless heap[0]!.data == #[if i == 2 then 17 else 42] do throwError "wrong edit across refusal"
    unless ok == (i == 0) && out == some expected do throwError "wrong snapshot after byte lookup"
  for (before,after_) in [(".ready = 1;",".ready = 0;"),("sizeof *result","sizeof *p0"),
      ("(x1) > ((uint64_t)(UINT64_C(1)))","(x1) > ((uint64_t)(UINT64_C(2)))")] do
    let definitions := u.unit.definitions.map (·.replace before after_)
    if (read {u with unit := {u.unit with definitions}}).isOk then
      throwError "accepted a changed snapshot at {before}"
  -- The private variant refers to the public result through a local typedef.
  let (graph,_) ← IO.ofExcept (src.prepareRoots "field")
  let u ← IO.ofExcept (r.emit src "field")
  let read := fun unit => (Views.Snapshots.header graph "field" r.symbol unit).bind fun e =>
    Views.Snapshots.inspect e (r.candidate graph "field")
  let _ ← IO.ofExcept (read u)
  let some (alias,_) := (Vive.C.Resources.read u.unit.declarations).aliases.head?
    | throwError "missing alias for the returned record"
  let declarations := "typedef struct { uint64_t f0; bool f1; } vv_other;" ::
    u.unit.declarations.map (·.replace (alias ++ " f0;") "vv_other f0;")
  if (read {u with unit := {u.unit with declarations}}).isOk then
    throwError "accepted an unrelated record with the same fields"
  let definitions := u.unit.definitions.map (·.replace ".f0.f1;" ".f1.f0;")
  if (read {u with unit := {u.unit with definitions}}).isOk then
    throwError "accepted a reversed record path"

run_cmd
  -- The common prefix compares two local windows in each group.
  let src ← Vive.Compiler.load "../../core/std/byte_scans.vive"
  let name := "byte_common_prefix"
  let (graph,_) ← IO.ofExcept (src.prepareRoots name)
  for fast in [false,true] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph name src (some fast))

  -- Folding the conditional removes both arms but leaves a dead labeled jump.
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn scan(src:bytes, edit dst:mutbytes, count seed:word):word
  last := seed
  i := 0
  while i < count
    x := src[i]?
    if last == x
      last = 1
    else
      last = 0
    dst[i] = (last +% x) & 255
    i +%= 1
  return last")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "scan")
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "scan" src (some true))

  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn change(edit data:mutbytes, first count:word) -> n:word
  range := edit data[first, count]
  if count > 0
    range[0] = 41
  return count")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "change")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "change" src)
  for (before,after) in [("(size_t)a1 :", "(size_t)a2 :"), (": a0.data)", ": NULL)")] do
    let definitions := a.product.unit.definitions.map (·.replace before after)
    if (Native.ViewC.Group.readGroup a.graph "change" a.header.wrapper.target {a.product.unit with definitions}).isOk then
      throwError "accepted a changed mutable window at {before}"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource
    "pub fn magnitude(src:bytes):word => src.u32le[@0] & word(i32.max)")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "magnitude")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "magnitude" src)
  let definitions := a.product.unit.definitions.map (·.replace "2147483647" "4294967295")
  if (Native.ViewC.Group.readGroup a.graph "magnitude" a.header.wrapper.target {a.product.unit with definitions}).isOk then
    throwError "accepted a mask that preserves the sign bit"

run_cmd
  -- Return a caller-selected code directly and through a helper.
  -- A short second view still follows the original refusal edge.
  for loop in ["  for i in ..a.len where a[i] != b[i]\n    return 0",
      "  i := 0\n  n := a.len\n  while i < n\n    if a[i] != b[i] return 0\n    i++"] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource ("pub fn agree(a b:bytes, yes:word):word\n" ++ loop ++ "
  return yes
pub fn compare a b:bytes -> r:word
  return agree(a,b,1)?"))
    for name in ["agree","compare"] do
      let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) src name (profile := some true))
      let u := hot.product.unit
      let wrong := u.definitions.map (·.replace "(memcmp)(a0.data+" "(memcmp)(a1.data+")
      if (Native.ViewC.Group.readGroup hot.graph name hot.header.wrapper.target {u with definitions := wrong}).isOk then
        throwError "accepted a byte comparison of the right view with itself"

run_cmd
  -- A strict upper bound of 16 excludes the initial probe. Raising it by one admits the probe.
  for (limit,grouped) in [(16,false),(17,true)] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource s!"pub fn field(data:bytes):word
  n := data.len
  if n < {limit}
    for i in ..n where data[i] < 32
      return i
    return n
  return 0")
    let (graph,_) ← IO.ofExcept (src.prepareRoots "field")
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "field" src (some true))
    let probes := hot.image.definition.worker.blocks.any fun (_,b) => b matches .lanes _
    unless probes == grouped do throwError "unexpected byte scan below {limit}"

run_cmd do
  -- The scalar arm at ordinal zero copies the byte. Nonzero
  -- starts subtract from the incoming word before masking.
  let scan := "pub fn differences(edit data:mutbytes, first stop seed:word) -> out:word
  carry := seed
  for i in first..stop
    value := data[i]
    carry = if i != 0 then (carry -% value) & 255 else value
    data[i] = carry
  return carry"
  let src ← IO.ofExcept (Vive.Compiler.fromSource scan)
  let (graph,_) ← IO.ofExcept (src.prepareRoots "differences")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "differences" src (some true))
  for (before,after_) in [("!defined(VV_LANES_PORTABLE)","defined(VV_LANES_PORTABLE)"),
      ("first + first","first"),(",16,0,1,2",",16,0,2,2"),("x,x,15,15","x,x,14,15")] do
    let wrong := hot.product.unit.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup hot.graph "differences" hot.header.wrapper.target {hot.product.unit with definitions := wrong}).isOk then
      throwError "accepted a changed byte scan at {before}"

  -- A raw initial byte can exceed one. Its successor compares
  -- against that entire byte before the Boolean carry takes over.
  let input ← IO.ofExcept (Vive.Compiler.fromSource (scan.replace "(carry -% value) & 255" "word(value != carry)"))
  let (graph,_) ← IO.ofExcept (input.prepareRoots "differences")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "differences" input (some true))
  let altered := hot.product.unit.definitions.map (·.replace "p[0] = p[1] = 0" "p[0] = 0")
  if (Native.ViewC.Group.readGroup hot.graph "differences" hot.header.wrapper.target {hot.product.unit with definitions := altered}).isOk then
    throwError "accepted a changed predicate scan"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "fn narrow(x:word):word
  a := f32.from_bits(x)?
  y := a + a
  return y.bits
fn wide(x:word):word
  a := f64.from_bits(x)
  y := a + a
  return y.bits
fn twice(x mode:word):word
  if mode == 4 return narrow(x)?
  return wide(x)?
pub fn head(src:bytes):word => twice(src.u32le[@0],4)?")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "head")
  let req : Request := {symbol := "vive_bytes", options := {optimizer := {contexts := false}}}
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect req graph "head" src)
  for (before,after) in [("L0: goto L1;", "L0: goto L3;"), ("if (vv_rt_p_2(", "if (vv_rt_p_3(")] do
    let definitions := a.product.unit.definitions.map (·.replace before after)
    if (Native.ViewC.Group.readGroup a.graph "head" a.header.wrapper.target {a.product.unit with definitions}).isOk then
      throwError "accepted a different floating call at {before}"

run_cmd
  -- The copied loop captures the XOR once and increments its
  -- private byte address. A short final field still refuses.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub proc lanes in slots:mutbytes base:word planes:word seed:word ok = err =
  locals i:word off:word bias:word value:word
  set i 0
loop:
  lt i planes else done
  shl off i 3
  xor bias seed 32768
  xor value base bias
  bytes.write slots off u64le value ?
  add base base 1
  add i i 1
  jump loop
done:
  return ok
end")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "lanes" (profile := some true))
  for (from_,to_) in [("_word_0 = a3 ^ UINT64_C(32768)","_word_0 = a3 ^ UINT64_C(32767)"),
                       ("_index_0 += UINT64_C(8);","_index_0 += UINT64_C(7);")] do
    let wrong := a.product.unit.definitions.map (·.replace from_ to_)
    if (Native.ViewC.Group.readGroup a.graph "lanes" a.header.wrapper.target {a.product.unit with definitions := wrong}).isOk then
      throwError "accepted a changed invariant or cached offset in the copied loop"

run_cmd
  -- In mode 2 the first sample exits. Other inputs to the same
  -- worker can still reach the later mode test.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "places: word
pub fn sample src:bytes i -> n
  return src[i]? ^ i
pub fn read_mode src:bytes edit pos, mode -> n
  while pos < src.len
    b := sample(src,pos)?
    if mode == 2 || b == 3 || mode == 1 && b == 2 return b
    pos++
  return 0
pub fn fixed src:bytes -> n
  pos := 0
  return read_mode(src,edit pos,2)?
pub fn variable src:bytes mode -> n
  pos := 0
  return read_mode(src,edit pos,mode)?")
  let _ ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "fixed")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "variable")
  let unit := a.product.unit
  let read := Native.ViewC.Group.readGroup a.graph "variable" a.header.wrapper.target
  let _ ← IO.ofExcept (read unit)
  -- Keep just the unconditional jump that the fixed caller emitted.
  let definitions := unit.definitions.map (·.replace "if (a2 == UINT64_C(1)) goto L8; " "")
  if (read {unit with definitions}).isOk then
    throwError "accepted a folded comparison on the variable mode"

run_cmd
  -- Only the low 16 quotient bits survive. The divisor still
  -- needs all 64 bits, including for the zero check.
  let source ← IO.ofExcept (Vive.Compiler.fromSource "pub fn low_quotient(data:bytes, x y:word) -> out:word
  return ((x / y) & 65535) ^ data.len")
  for mode in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) source "low_quotient")
    let wrong := a.product.unit.definitions.map (·.replace "d = a2;" "d = (uint32_t)a2;")
    if (Native.ViewC.Group.readGroup a.graph "low_quotient" a.header.wrapper.target {a.product.unit with definitions := wrong}).isOk then
      throwError "accepted a quotient with its divisor truncated before the zero test"

run_cmd
  -- A reset before the second outer lap needs a fresh check of both spans.
  let source ← Vive.Compiler.load "../../core/tests/integration/ordered_loops/transfers.vive"
  let root := "shared_spans"
  let (graph,_) ← IO.ofExcept (source.prepareRoots root)
  for mode in [false,true] do
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) graph root (origin := source) (profile := some true))
    let wrong := hot.product.unit.definitions.map
      (·.replace "L8: s11 = a6; goto L9_entry;" "L8: s11 = a6; goto L9_ordered_0_9;")
    if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := wrong}).isOk then
      throwError "accepted an inner loop without checking its entry bounds"

run_cmd
  -- The column stride separates writes only when its row extent fits.
  let source ← Vive.Compiler.load "../../core/tests/integration/loop_affine/kernels.vive"
  let root := "transpose_band"
  let (graph,_) ← IO.ofExcept (source.prepareRoots root)
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := source) (profile := some true))
  let overlap := hot.product.unit.definitions.map (·.replace "aff_rows <= UINT64_C(16)" "aff_rows <= UINT64_C(17)")
  if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := overlap}).isOk then
    throwError "accepted a tiled transpose whose destinations overlap at adjacent columns"

run_cmd
  -- A shifted column index changes the destination of every plane.
  let source ← Vive.Compiler.load "../../benchmarks/studies/avutil/subjects/samplefmt/format.vive"
  let root := "sample_fill"
  let (graph,_) ← IO.ofExcept (source.prepareRoots root)
  for mode in [false,true] do
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) graph root (origin := source) (profile := some true))
    let wrong := hot.product.unit.definitions.map (·.replace " = aff_column;" " = aff_column + 1;")
    if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := wrong}).isOk then
      throwError "accepted a shifted plane index in the copied loop"

run_cmd
  let src ← Vive.Compiler.load "../../core/std/byte_search.vive"
  for name in ["byte_find","byte_trim_start"] do
    let (p,_) ← IO.ofExcept (src.prepareRoots name)
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) p name src (some true))
    let some (stop,done_) := hot.image.all.findSome? (fun f => f.worker.blocks.findSome? fun
      | (_, .seeking scan) => match scan.fallback with
        | .branch _ _ no => scan.exit?.map (·,no)
        | .jump _ => none
      | _ => none) | throwError "missing direct exit in {name}"
    let unit := hot.product.unit
    let byte := if name == "byte_find" then "*hit" else "data[n]"
    let edits := [(s!"{byte}; goto {stop};", s!"{byte}; goto {done_};")] ++
      if name == "byte_find" then
        [("(data,(int)needle,count)", "(data,(int)needle,count+1)"),("(uintptr_t)a0.data","(uintptr_t)data")]
      else []
    for (from_,to_) in edits do
      let wrong := unit.definitions.map (·.replace from_ to_)
      if (Native.ViewC.Group.readGroup hot.graph name hot.header.wrapper.target {unit with definitions := wrong}).isOk then
        throwError "accepted an altered search in {name}"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn escaped(src:bytes)
  count := src.len
  i := 0
  next:
  guard i < count else done
  bytes.load byte src i ?
  i +%= 1
  guard byte >= 128 else next
  bytes.load byte src i ?
  guard byte < 128
  i +%= 1
  goto next
  done:
  return")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "escaped")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "escaped" src (some true))
  let some (bound,miss) := hot.image.all.findSome? (fun f => f.worker.blocks.findSome? fun
    | (_, .seeking scan) => scan.exit?.map (scan.direct,·)
    | _ => none) | throwError "missing masked scan"
  let unit := hot.product.unit
  let edits := [[("q7 &", "q0 &")], [("+ 56, sizeof q7", "+ 48, sizeof q7")],
    [(">= 64)", ">= 63)")], [("} goto " ++ bound ++ ";", "} goto " ++ miss ++ ";")],
    [(") == UINT64_C(0)) ++", ") != UINT64_C(0)) ++")],
    [("& UINT64_C(128)", "& UINT64_C(0)"), ("& UINT64_C(9259542123273814144)", "& UINT64_C(0)")]]
  for edit in edits do
    let wrong := unit.definitions.map fun text => edit.foldl (fun s (a,b) => s.replace a b) text
    if (Native.ViewC.Group.readGroup hot.graph "escaped" hot.header.wrapper.target {unit with definitions := wrong}).isOk then
      throwError "accepted an altered masked scan"

run_cmd
  let text := "arithmetic checked
pub fn search(src:bytes, key start stop:word) -> at:word
  i := start
  while i < stop
    v := src[i]
    if v == key
      return i
    i = 1 + i
  return i"
  let src ← IO.ofExcept (Vive.Compiler.fromSource text)
  let (graph,_) ← IO.ofExcept (src.prepareRoots "search")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "search" src (some true))
  let u := hot.product.unit
  let wrong := u.definitions.map (·.replace "UINT64_C(18446744073709551614)" "UINT64_C(0)")
  if (Native.ViewC.Group.readGroup hot.graph "search" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a checked increment that can refuse inside the skipped prefix"
  let src ← IO.ofExcept (Vive.Compiler.fromSource (text.replace "v == key" "v < 32 && v != key"))
  let (graph,_) ← IO.ofExcept (src.prepareRoots "search")
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "search" src (some true))

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "arithmetic wrapping
pub fn scan(data:bytes, count:word) -> at:word
  i := 0
  while i < count
    v := data[i]
    if v >= 2 return 300
    if v < 1 && v != 1 return 300
    i++
  return i")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "scan")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "scan" src (some true))
  let u := hot.product.unit
  let wrong := u.definitions.map (·.replace ") break; if (" ") continue; if (")
  if (Native.ViewC.Group.readGroup hot.graph "scan" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a scan that advances instead of stopping on a rejected byte"

run_cmd
  -- A destination ahead of its source can read bytes from prior
  -- writes, so changing the helper's direction changes the result.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn copy(edit data:mutbytes, src n:word) -> last:word
  i, value := 0, 0
  while i < n
    value = data[i + src]
    data[i + 3] = value
    i = 1 + i
  return value")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "copy" (profile := some true))
  let u := hot.product.unit
  let wrong := u.definitions.map (·.replace "(size_t)(skip * 1), 1, false" "(size_t)(skip * 1), 1, true")
  if (Native.ViewC.Group.readGroup hot.graph "copy" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a backwards prefix in a forward overlap"

run_cmd
  -- Each full copy reads back the last destination cell, including
  -- when an earlier store supplied the final source byte.
  for (body,before,after_) in [
      ("value = data[src]\n    data[dst] = value\n    src++\n    dst++","bytes - 1","bytes"),
      ("src--\n    dst--\n    value = data[src]\n    data[dst] = value",")[0];",")[1];")] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource ("arithmetic wrapping
pub fn shift(edit data:mutbytes, val src dst count:word) -> out:word
  value := 777
  while count != 0
    " ++ body ++ "
    count--
  return value"))
    let (graph,_) ← IO.ofExcept (src.prepareRoots "shift")
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "shift" src (some true))
    let u := hot.product.unit
    for (x,y) in [(before,after_),("laps >= UINT64_C(2)","laps >= UINT64_C(0)")] do
      let wrong := u.definitions.map (·.replace x y)
      if (Native.ViewC.Group.readGroup hot.graph "shift" hot.header.wrapper.target {u with definitions := wrong}).isOk then
        throwError "accepted an invalid final cell after an ordered copy at {x}"

run_cmd
  -- A short view can refuse after several complete groups. An
  -- earlier high byte ends the scalar loop before that refusal.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn prefix data:bytes first stop:word -> count:word
  i := first
  head:
  guard i < stop else done
  guard data[i] < 133 else done
  i++
  goto head
  done:
  count = i")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "prefix" (profile := some true))
  let u := hot.product.unit
  let wrong := u.definitions.map (·.replace "(lv0) < (uint8_t)" "(lv0) <= (uint8_t)")
  if (Native.ViewC.Group.readGroup hot.graph "prefix" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a speculative group that would skip a stopping byte"

run_cmd
  let source ← Vive.Compiler.load "../../core/bench/optimizer/byte-loops/loops.vive"
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) source "sum_range" (profile := some true))
  let u := hot.product.unit
  -- The original batch of maximal bytes exactly fills its uint32_t
  -- accumulator. The next lane would discard a carry on assignment.
  let wrong := u.definitions.map (·.replace "UINT64_C(16843009)" "UINT64_C(16843010)")
  if (Native.ViewC.Group.readGroup hot.graph "sum_range" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a partial byte sum that could lose the high bit"

run_cmd
  for shift in [">>%",">>"] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource s!"domain Width = 1..=9
pub fn put(dst:mutbytes, n value:word):word
  width := Width(n)?
  dst[0] = u8.from_bits(u32.from_bits(value) {shift} n)
  return word(width)")
    let (graph,_) ← IO.ofExcept (src.prepareRoots "put")
    let checked ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "put" (origin := src))
    let unit := checked.product.unit
    let read := Native.ViewC.Group.readGroup checked.graph "put" checked.header.wrapper.target
    let _ ← IO.ofExcept (read unit)
    for (a,b) in [("UINT64_C(9)","UINT64_C(8)"),("uint64_t value;","uint8_t value;"),
        ("(((uint64_t)(a2)))","(((uint64_t)(a1)))"),(" & 31)"," & 7)")] do
      let replaced := unit.definitions.map (·.replace a b)
      if (read {unit with definitions := replaced}).isOk then
        throwError "accepted a different integer expression at {a}"


run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub fn mask(edit dst:mutbytes, raw:word):word
  dst[0]? = u8.from_bits(raw)
  x := word(i32.from_bits(raw))?
  return x & word(u32.max)")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "mask")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "mask" src)
  let u := a.product.unit
  let old : Array UInt8 := Array.replicate 8 193
  for n in ([17,0x1000000ff,0x80000001] : List UInt64) do
    let h : ABI.Caller := ⟨fun j => if j == 0 then 16 else 32,[.view ⟨some ⟨0,0⟩,1⟩,.word n],fun _ => some ⟨1,0⟩,false⟩
    let .returned (.flag ok) out := ABI.call u.definitions a.header.wrapper .specified 32 h #[ByteArray.mk #[0],ByteArray.mk old]
      | throwError "missing signed conversion"
    let pass := n != 0x80000001
    let result := if pass then (Array.replicate 8 0).set! 0 n.toUInt8 else old
    unless ok == pass && out[0]!.data == #[n.toUInt8] && out[1]!.data == result do
      throwError "wrong signed conversion or byte edit"
  let definitions := u.definitions.map (·.replace "< ((int32_t)" "> ((int32_t)")
  if (Native.ViewC.Group.readGroup a.graph "mask" a.header.wrapper.target {u with definitions}).isOk then
    throwError "accepted a reversed signed limit"

run_cmd
  let src ← Vive.Compiler.load "../../surface/tests/libraries/byte-module-dag/sibling.vive"
  let name := "paint_put"
  let (g,_) ← IO.ofExcept (src.prepareRoots name)
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) g name src (profile := some true))
  let u := a.product.unit
  let definitions := u.definitions.map (·.replace "s5 == UINT64_C(2)" "s5 == UINT64_C(3)")
  if (Native.ViewC.Group.readGroup a.graph name a.header.wrapper.target {u with definitions}).isOk then
    throwError "accepted a count with a different guarded limit"

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "variant Reply = Missing | Found present:bool derive copy forget
fn read_flag(view data:bytes, val active:bool):Reply
  if data.len == 0 return Reply.Missing()
  return Reply.Found(active)
fn get_flag(val cell:Reply):bool
  if cell.tag == Reply::Missing return false
  match cell
    Missing =>
      return false
    Found(v) =>
      return v
pub fn decide(view data:bytes, val enabled:bool):bool
  cell := read_flag(data, enabled)?
  return get_flag(cell)?")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "decide")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "decide" src)
  let u := a.product.unit
  for n in [0,1] do
    for b in [0,1] do
      let h : ABI.Caller := ⟨fun j => if j == 0 then 16 else 32,[.view ⟨some ⟨0,0⟩,n⟩,.word b],fun _ => some ⟨1,0⟩,false⟩
      let .returned (.flag true) out := ABI.call u.definitions a.header.wrapper .specified 100 h
        #[ByteArray.mk #[19],ByteArray.mk (Array.replicate 8 193)] | throwError "missing variant reply"
      let active := if n == 0 then 0 else b.toUInt8
      unless out[1]!.data == (Array.replicate 8 0).set! 0 active do throwError "wrong flag payload"
  for (old,new) in [("= (*a1);","= false;"),("= (*a0);","= (*a0).f0;"),(".tag;",".f0;")] do
    let definitions := u.definitions.map (·.replace old new)
    if (Native.ViewC.Group.readGroup a.graph "decide" a.header.wrapper.target {u with definitions}).isOk then
      throwError "accepted a changed variant transfer at {old}"

run_cmd
  let src ← Vive.Compiler.load "../../surface/tests/algorithms/storage-uvarint/source.vive"
  let (graph,_) ← IO.ofExcept (src.prepareRoots "read")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "read" src (profile := some true))
  let unit := a.product.unit
  let read := Native.ViewC.Group.readGroup a.graph "read" a.header.wrapper.target
  let _ ← IO.ofExcept (read unit)
  -- The second arm has no tag test. Its ordered payload is available
  -- only when the first test refused the other arm.
  for (old,new) in [(".tag == 0",".tag == 1"),(".f0; ",".f1; ")] do
    if (read {unit with definitions := unit.definitions.map (·.replace old new)}).isOk then
      throwError "accepted a different arm or payload at {old}"
  let declarations := unit.declarations.map (·.replace "uint64_t f1;" "uint8_t f1;")
  if (read {unit with declarations}).isOk then throwError "accepted a narrow payload field"

run_cmd
  let src ← Vive.Compiler.load "../../surface/tests/algorithms/ico-bitmap/modules/ico_bitmap.vive"
  let (graph,_) ← IO.ofExcept (src.prepareRoots "rewrite")
  -- The little-endian width reader cannot commit a 16-byte batch.
  let _ ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "rewrite" src (profile := some true))

run_cmd
  let source ← Vive.Compiler.load "../../core/std/json.vive"
  let name := "json_quoted_len"
  let (graph,_) ← IO.ofExcept (source.prepareRoots name)
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph name (origin := source) (profile := some true))
  let u := hot.product.unit
  let read := Native.ViewC.Group.readGroup hot.graph name hot.header.wrapper.target
  let _ ← IO.ofExcept (read u)
  for (before,after_) in [("UINT64_C(1) : lv3","UINT64_C(0) : lv3"), ("last12 = lv4","last12 = lv3"),
      ("const uint8_t lv1","const uint8_t later = (UINT64_C(0) && lv4); const uint8_t lv1"),
      ("UINT64_C(4294967295)","UINT64_C(4294967296)")] do
    let wrong := u.definitions.map (·.replace before after_)
    if (read {u with definitions := wrong}).isOk then
      throwError "accepted changed paired counts at {before}"

run_cmd
  -- Each ordinary word update wraps. The destination advances first.
  let source ← IO.ofExcept (Vive.Compiler.fromSource "pub proc move in out:mutbytes i:word j:word left:word ok = err =
  locals x:word
head: eq left 0 -> done load
load: bytes.read x out i u8 ?
  bytes.write out j u8 x ?
  sub j j 18446744073709551615
  jump advance
advance: add i 1 i
  add left left 18446744073709551615
  jump head
done: return ok
end")
  let (graph,_) ← IO.ofExcept (source.prepareRoots "move")
  let cold ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "move" source (some false))
  let u := cold.product.unit
  unless u.definitions.any (fun t => (t.splitOn "memmove(").length > 1) do
    throwError "missed the directional move"
  let wrong := u.definitions.map (·.replace "UINT64_C(1) + (*a1)" "UINT64_C(2) + (*a1)")
  if (Native.ViewC.Group.readGroup cold.graph "move" cold.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a move whose source cursor skips a byte"

run_cmd
  let source ← Vive.Compiler.load "../../core/std/byte_ranges.vive"
  for name in ["byte_move","byte_repeat_prefix"] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) source name (profile := some true))

run_cmd
  let source ← Vive.Compiler.load "../../core/std/strided_copy.vive"
  for name in ["byte_copy_rows","byte_fill_rows"] do
    let (graph,_) ← IO.ofExcept (source.prepareRoots name)
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph name (origin := source) (profile := some true))
    let some p := hot.graph.findProc? name | throwError "missing row operation {name}"
    for ins in p.code do
      if let .step (.openWindow w) .. := ins then
        if (Native.Transfers.Separation.inspect hot.graph name [⟨name,w.dst,w.source⟩]).isOk then
          throwError "treated a local window as disjoint from its own parent"

run_cmd
  -- Each arm must check the current stop against both byte views.
  for arithmetic in ["checked","wrapping"] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource ("arithmetic " ++ arithmetic ++ "
pub fn checksum(a b:bytes, first count:word) -> value:word
  stop := first + count
  i, h := first, 0
  while i < stop
    h = ((h ^ a[i]) * 23) ^ b[i]
    i++
  return h"))
    let (graph,_) ← IO.ofExcept (src.prepareRoots "checksum")
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "checksum" src (some true))
    let u := hot.product.unit
    let wrong := if arithmetic == "checked" then
        u.definitions.map (·.replace "a0.len / UINT64_C(1)" "(a0.len + UINT64_C(1))")
      else u.definitions.map (·.replace "vv_rt_loop_span(laps, a1.len," "vv_rt_loop_span(laps, a0.len,")
    if (Native.ViewC.Group.readGroup hot.graph "checksum" hot.header.wrapper.target {u with definitions := wrong}).isOk then
      throwError "accepted an incorrect {arithmetic} loop capacity"

run_cmd
  -- The post-test permits one last two-byte read across the
  -- nominal stop. Its second span must cover the extra byte.
  let source ← Vive.Compiler.load "../../core/tests/integration/ordered_loops/transfers.vive"
  let root := "posttested"
  let (graph,_) ← IO.ofExcept (source.prepareRoots root)
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := source) (profile := some true))
  let missing := hot.product.unit.definitions.map (·.replace
    "UINT64_C(1), false, UINT64_C(1), false, UINT64_C(2))"
    "UINT64_C(1), false, UINT64_C(0), false, UINT64_C(2))")
  if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := missing}).isOk then
    throwError "accepted a post-tested loop with its second span shifted to the first byte"

run_cmd
  -- The helper rejects a marker and can publish every other selected byte.
  let source ← Vive.Compiler.load "../../core/bench/packed-lanes/selection.vive"
  let (graph,_) ← IO.ofExcept (source.prepareRoots "fallible")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "fallible" (origin := source) (profile := some true))
  let narrowed := hot.product.unit.definitions.map (·.replace "if (value > UINT64_C(255))" "if (value > UINT64_C(254))")
  if (Native.ViewC.Group.readGroup hot.graph "fallible" hot.header.wrapper.target {hot.product.unit with definitions := narrowed}).isOk then
    throwError "accepted an element map that refuses byte 255"
  -- Here the mapper uses only the low six bits of the sample as a shift count.
  let (graph,_) ← IO.ofExcept (source.prepareRoots "backwardsargs")
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "backwardsargs" (origin := source) (profile := some true))
  let (graph,_) ← IO.ofExcept (source.prepareRoots "lane2be")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "lane2be" (origin := source) (profile := some true))
  let reversed := hot.product.unit.definitions.map (·.replace "const size_t lane = 1 - (a2 >> 3)" "const size_t lane = (a2 >> 3)")
  if (Native.ViewC.Group.readGroup hot.graph "lane2be" hot.header.wrapper.target {hot.product.unit with definitions := reversed}).isOk then
    throwError "accepted a little-endian lane index in a big-endian map"

run_cmd
  -- Check the independently advancing destination in the packed row and
  -- the descending source offset in the narrowing reverse map.
  for (path, root) in [("packed-lanes/packed-row", "extract_packed"), ("byte-map/reverse", "narrow")] do
    let source ← Vive.Compiler.load s!"../../core/bench/{path}.vive"
    let (graph,_) ← IO.ofExcept (source.prepareRoots root)
    discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := source) (profile := some true))

run_cmd
  let source ← IO.ofExcept (Vive.Compiler.fromSource "proc step in sample:word ok = err =
  add sample sample 1
  return ok
end
proc mask in sample:word key:word ok = err =
  xor sample sample key
  return ok
end
pub map advance inplace u16be step
pub map mask_inplace inplace u16be mask with word
pub map mask_copy u16be u16be mask with word
")
  for root in ["advance","mask_inplace","mask_copy"] do
    let (graph,_) ← IO.ofExcept (source.prepareRoots root)
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := source) (profile := some true))
    if root == "mask_copy" then
      let defs := hot.product.unit.definitions.map (·.replace "vv_copy_disjoint(a1.data, a0.data, (size_t)s4);" "")
      if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := defs}).isOk then
        throwError "accepted an empty transfer between distinct descriptors"

run_cmd
  let source ← Vive.Compiler.load "../../core/bench/byte-map/continuation.vive"
  let (graph,_) ← IO.ofExcept (source.prepareRoots "fallible_pair")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "fallible_pair" (origin := source) (profile := some true))
  for (before,after_) in [
      ("(a1.data + i * 2)[1] = (uint8_t)value;", "(a1.data + i * 2)[1] = (uint8_t)(value >> 8);"),
      (" <= a1.len)", " / 2 <= a1.len)")] do
    let definitions := hot.product.unit.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup hot.graph "fallible_pair" hot.header.wrapper.target {hot.product.unit with definitions}).isOk then
      throwError "accepted an altered packed map at {before}"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "fn last(frame:bytes) -> value:word => word(frame[frame.len - 1])
pub fn marker(frame:bytes, tail index:word) -> value:word
  if tail != 0 return last(frame)?
  return word(frame[index])
pub fn route(frame:bytes, tail index:word) -> value:word
  if tail > 1
    v := 0
    for i in ..frame.len
      v = (v <<% 3) ^ word(frame[i])
    return v
  return marker(..)?
pub fn head(frame:bytes) -> value:word
  first := route(frame, 0, 0)?
  return first + route(frame, 0, 1)?
pub fn both(frame:bytes, tail:word) -> value:word
  first := route(frame, 0, 0)?
  return first + marker(frame, tail, 1)?")
  for root in ["head","route","marker","both"] do
    let (graph,_) ← IO.ofExcept (input.prepareRoots root)
    let checked ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := input))
    -- The proof may compare directly to a source graph containing
    -- eliminated callees. Check the workers selected from the actual C.
    let emitted := checked.image.all.any (fun f => f.proc.decl.name == "last")
    if emitted != (root != "head") then
      throwError "incorrect specialization of public byte selector in {root}"

run_cmd
  -- Adding a common sign mask must not hide the two smaller workers.
  -- The subtraction and division paths cost too much to keep both copies.
  for sign in ["mask","0x80000000"] do
    for (ops,count) in [("0 1",2),("2 3",0)] do
      let input ← IO.ofExcept <| Vive.Compiler.fromSource s!"places: word
arithmetic wrapping

pub fn apply op a b sign -> bits
  x := f32.from_bits(a)?
  y := f32.from_bits(b)?
  if op == 0 return (x + y).bits
  if op == 1 return (x * y).bits
  if op == 2 return (x - y).bits ^ sign
  if op == 3 return (x / y).bits ^ sign
  fail

pub fn rows edit bank:mutbytes, values:bytes mode mask
  static for op in [{ops}]
    if mode == op
      for i in ..(bank.len / 4)
        at := 4 * i
        a := bank.u32le[@at]
        b := values.u32le[@at]
        bank.u32le[@at] = apply(op a b {sign})?.low
      return"
      let (graph,_) ← IO.ofExcept (input.prepareRoots "rows")
      let plan := Vive.Core.ContextCalls.prepare graph "rows" {}
      if (plan.choices.toList.countP (·.2.source == "apply")) != count then
        throwError "incorrect specialization of arithmetic operations {ops} with {sign}"
      -- Check the specialized calls on the ordinary target. The IEEE
      -- vector prefix in the speed profile is outside the C reader.
      let _ ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "rows"
        (origin := input) (profile := some false))

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "proc pick in x:word ok x err x
  eq x 0 else skip
  add x x 1
skip: return ok
end

pub proc direct in a?:word ok a err a
  set a 1
  call pick a -> done done
done:
  return ok
end

pub proc joined in a?:word b?:word ok a b err a b !{spawn}
  set a 1
  set b 0
  call pick a -> visit done
visit:
  parallel pick a | pick b -> done done done done done
done:
  return ok
end")
  for root in ["direct","joined"] do
    let (graph,_) ← IO.ofExcept (input.prepareRoots root)
    let plan := Vive.Core.ContextCalls.prepare graph root {}
    if plan.choices.contains "pick" != (root == "direct") then
      throwError "incorrect specialization of the shared worker in {root}"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "pub fn advance(src:bytes, edit i:word)\n  i += 1\n  guard i < src.len")
  let g ← IO.ofExcept (Objects.specialize {symbol := "vive_entry"} input "advance")
  let units := Vive.Compiler.Coverage.products input g "advance"
  let p ← IO.ofExcept units.workers
  let emitted ← IO.ofExcept p.emitted.get
  let name := p.lowering.toModule.symbol "advance"
  let read := fun u => Views.readBody g "advance" name u (Candidate.from units.lowering)
  let _ ← IO.ofExcept (read emitted.unit)
  let definitions := emitted.unit.definitions.map (·.replace "(*a1) + UINT64_C(1)" "(*a1) + UINT64_C(2)")
  if (read {emitted.unit with definitions}).isOk then throwError "accepted the wrong cursor increment"

private def checkEdits (src : String) (changes : List (String × String)) (worker : String → String := id) :
    Lean.Elab.Command.CommandElabM (Vive.C.Views.Public.Edits × List String) := do
  let input ← IO.ofExcept (Vive.Compiler.fromSource src)
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input "step")
  let raw ← IO.ofExcept (r.emit input "step")
  let read := fun product => (Views.editHeader r.symbol (.ok product)).bind fun h =>
    Views.readEdits g "step" h (r.candidate g "step")
  let a ← IO.ofExcept (read raw)
  let entry := {raw with unit := {raw.unit with definitions := [a.text]}}
  let units := {Vive.Compiler.Coverage.products input g "step" with external := .pure (.ok entry)}
  let some report := Vive.Compiler.Coverage.viewReports g a.body.original (Typing.certify g _) units
    | throwError "missing edit admission report"
  let .object fields := report.views | throwError "missing edit admission report"
  unless (fields.lookup "established").isSome && (report.linked ()).isNone do
    throwError "expected only pointer preflight without a worker"
  for (before,after) in changes do
    let definitions := raw.unit.definitions.map fun t => worker (t.replace before after)
    if (read {raw with unit := {raw.unit with definitions}}).isOk then
      throwError "accepted changed C for a word input at {before}"
  return (a.header,raw.unit.definitions)

run_cmd
  let (entry,defs) ← checkEdits
    "pub fn step(edit dst:mutbytes, edit i:word):word
  dst[i] = 17
  i += 1
  guard i < dst.len
  return i"
    [("alignof(uint64_t)","alignof(uint32_t)"), ("x0, x1, &x2","x0, &x2, x1")]
  for big in [false,true] do
    let h : ABI.Caller := ⟨fun _ => 16,[.view ⟨some ⟨0,16⟩,2⟩,.word 1],fun j => some ⟨0,8*j⟩,big⟩
    let some heap := ABI.publish h [1,93] #[ByteArray.mk (Array.replicate 18 0)] | throwError "bad cursor backing"
    let run := fun h => ABI.Edits.call entry defs .specified 32 h heap
    let .returned (.flag false) after := run h | throwError "expected refusal after the edit"
    unless after[0]!.data[17]! == 17 && h.read 0 after == some 2 && h.read 1 after == some 93 do
      throwError "lost an edit or published the staged result on refusal"
    let .returned (.flag false) bad := run {h with results := fun _ => h.results 0}
      | throwError "accepted a result overlapping the cursor"
    unless bad[0]!.data == heap[0]!.data do throwError "changed storage before admission"
  let (pair,raw) ← checkEdits
    "pub fn step(edit dst:mutbytes, edit offset value:word)
  dst.u16le[@offset]? = value"
    [("x0, *x1, *x2","x0, *x2, *x1")]
  let h : ABI.Caller := ⟨fun _ => 16,[.view ⟨some ⟨0,16⟩,2⟩,.word 0,.word 258],fun j => some ⟨0,8*j⟩,false⟩
  let some heap := ABI.publish h [0,258] #[ByteArray.mk (Array.replicate 18 0)] | throwError "missing word inputs"
  let .returned (.flag true) after := ABI.Edits.call pair raw .specified 2 h heap | throwError "packed write failed"
  unless after[0]!.data[16]! == 2 && after[0]!.data[17]! == 1 && h.read 0 after == some 0 && h.read 1 after == some 258 do
    throwError "packed write changed its captured operands"
  let _ ← checkEdits
    "pub fn step(limit:word, edit i:word) -> before:word after:word upper:word
  old := i
  i += 1
  guard i < limit
  return old, i, limit"
    [("UINT64_C(24))) {\n    if ((uintptr_t)x1 % alignof(uint64_t)) return false;", "UINT64_C(24))) {")]

  let (entry,_) ← checkEdits
    "pub fn step(edit i:word, limit:word) -> low:word high:word
  guard i < limit
  return i, limit"
    [("*x0, x1, &x2","x0, x1, &x2")]
  unless entry.captures == [0] do throwError "lost the captured cursor"

  let _ ← checkEdits
    "pub fn step(edit i:word, limit:word) -> low:word high:word
  i += 1
  guard i < limit
  return i, limit"
    [("p_0(x0, x1, &x2","p_0(*x0, x1, &x2")]
    (fun t => (t.replace "*restrict a0" "a0").replace "(*a0)" "a0")

  let (entry,defs) ← checkEdits
    "pub fn step(take left right:word) -> right left
  return"
    [("*result0 = x1;","*result0 = x0;")]
  let h : ABI.Caller := ⟨fun _ => 16,[.word 19,.word 5],fun j => some ⟨0,8*j⟩,false⟩
  let .returned (.flag true) after := ABI.Edits.call entry defs .specified 4 h #[ByteArray.mk (Array.replicate 16 0)]
    | throwError "failed to return the taken words"
  unless h.read 0 after == some 5 && h.read 1 after == some 19 do throwError "reordered taken words"

private def checkObject (name src : String) (changes : List (String × String)) :
    Lean.Elab.Command.CommandElabM Unit := do
  let input ← IO.ofExcept (Vive.Compiler.fromSource src)
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input name)
  let worker ← IO.ofExcept (r.prepare g name)
  let raw ← IO.ofExcept (r.emit input name)
  let read := ObjectExports.readArtifact g worker.lowering name r.symbol
  let _ ← IO.ofExcept (read (.ok raw))
  for (before,after) in changes do
    let definitions := raw.unit.definitions.map (·.replace before after)
    if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
      throwError "accepted changed C for {name} at {before}"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn less(i:word):bool => i < 9")
  let raw ← IO.ofExcept ((request false).emit input "less")
  let wrong := raw.unit.definitions.getLast!.replace "uint64_t *result" "bool *result"
  if (Vive.C.Scalar.Parser.parseAdapter wrong).isSome then throwError "accepted a byte-sized Boolean result"
  checkObject "add" "domain Small = -32..=31\narithmetic trap\npub fn add(a b:Small):Small => a + b"
    [("(x1) <", "(x0) <"), ("(x1) > ((int64_t)(UINT64_C(31)))", "(x1) > ((int64_t)(UINT64_C(32)))"),
     ("vv_rt_p_0(&x0, &x1, &x2) != 1", "!vv_rt_p_0(&x0, &x1, &x2)")]
  checkObject "pick" "domain Small = 0..=3\npub fn pick(src:bytes, i:Small):bool => src[i] == 0"
    [("(x1) > ((uint64_t)(UINT64_C(3)))", "(x1) > ((uint64_t)(UINT64_C(4)))")]
  checkObject "eager" "domain Word = word\narithmetic trap\npub fn eager(n:Word):Word => 0 & (n / 0)"
    [("L0: goto L3;", "L0: goto L2;"), ("goto F0;", "return false;")]
  checkObject "flag"
    "pub fn flag(src:view<bool>, i:word, tag:i16) -> before:word active:bool after:i16
  found := src[i]
  return i, found, tag"
    [("uint64_t *result1", "bool *result1"), ("bool x4;", "uint64_t x4;"),
     ("uint64_t x3;", "bool x3;"), ("*result1 = x4;", "*result1 = x3;")]
  let fast := " || vv_byte_ranges_overlap(p0, n0 * sizeof *p0, result_group"
  checkObject "classify"
    "pub fn classify(src:view<i16>, i:word) -> index:word negative:bool limit:word
  x := src[i]
  return i, x < 0, src.len"
    [("result_group = result2;", "result_group = result0;"),
     ("UINT64_C(16)) result_group", "UINT64_C(8)) result_group"),
     ("result_group, UINT64_C(24)", "result_group, UINT64_C(16)"),
     ("vv_element_range_valid(p0, n0, sizeof *p0, alignof(int16_t))" ++ fast,
      "vv_byte_range_valid(p0, n0 * sizeof *p0)" ++ fast),
     ("if (vv_byte_ranges_overlap(result1, sizeof *result1, result2, sizeof *result2)) return false;", "")]
  checkObject "same"
    "pub fn same(a b:view<i16>) -> ok:word => a == b"
    [("p0, n0, sizeof *p0", "p0, n1, sizeof *p0"), ("== 0); goto", "!= 0); goto")]
  -- When offset and count coincide, swapping the order of the bounds checks is invisible.
  checkObject "matches"
    "pub fn matches(data signature:bytes, start:word) -> same:word => data[start,start] == signature"
    [("a0.len ||", "a1.len ||"), ("(size_t)a2 :", "(size_t)a2 * 2 :")]
  checkObject "read_field"
    "record Row repr C data:u8[4] derive copy forget
fn change(edit rows:mutview<Row>, i:word) -> offset:word
  rows[0].data[0] = 9
  return i
pub fn read_field(edit bytes:mutbytes, i:word) -> old:word
  let rows:mutview<Row>
  view.open rows bytes 0 1 ?
  return rows[0].data.u16be[@change(edit rows,i)?]"
    [("const uint8_t *)","const uint16_t *)"), (".len - 2)",".len - 1)")]

open Vive.C.Objects.Machine in
run_cmd do
  let row (decl octal : String) := decl ++ " = { (const uint8_t *)\"\\" ++ octal ++ "\", 1 }; "
  let read decl := Initialized.parseWith (support []) (
    "static inline bool f(uint64_t a) { " ++ row "vv_bytes x" "000" ++ "uint64_t y; " ++
      row decl "377" ++ "goto L0; L0: return true; }")
  let some w := read "vv_bytes z" | throwError "unrecognized mixed C declarations"
  unless w.values == [some #[0],none,some #[255]] do throwError "misplaced C initializer"
  for decl in ["vv_bytes a", "vv_bytes y", "const vv_bytes z", "vv_bytes *restrict z"] do
    if (read decl).isSome then throwError "accepted initialized declaration {decl}"

private def checkLiteral (input : Checked) (root : String) (changes : List (String → String)) :
    Lean.Elab.Command.CommandElabM Unit := do
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input root)
  let worker ← IO.ofExcept (r.prepare g root)
  let raw ← IO.ofExcept (r.emit input root)
  let read := Native.ObjectC.Machine.Literals.inspect g root (worker.lowering.toModule.symbol root)
  unless (read raw.unit).isSome do throwError "uncertified literal worker {root}"
  for (edit,i) in changes.zipIdx do
    let definitions := raw.unit.definitions.map edit
    if (read {raw.unit with definitions}).isSome then throwError "accepted alteration {i} of {root}"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "pub fn markers(data:bytes, i:word):word\n  guard data[..2] == \"X\\0\"\n  guard data[2,2] == \"Y\\0\"\n  return data[i]")
  let swap (text : String) :=
    ((text.replace "\\130\\000" "@").replace "\\131\\000" "\\130\\000").replace "@" "\\131\\000"
  let check := "if (!(a1 < a0.len)) goto L8;"
  checkLiteral input "markers" [swap, (·.replace check "if (!(a1 <= a0.len)) goto L8;"),
    (·.replace check "if (!(a1 < a0.len)) goto L7;"), (·.replace check "")]
  let ascii ← Vive.Compiler.load "../../core/std/ascii_digits.vive"
  checkLiteral ascii "ascii_hex_suffix"
    [(·.replace "n % d" "n / d"), (·.replace "a0.data[s3]" "a0.data[s4]"), (·.replace "(uint64_t)s7" "(uint64_t)s6")]

run_cmd
  let src ← IO.ofExcept (Vive.Compiler.fromSource "fn pair(edit a b:mutbytes) -> x:mutbytes@a, y:bytes@b
  return a, b
pub fn relay(edit a b:mutbytes):word
  x y := pair(edit a, edit b)?
  x[0] = y[0]
  return x.len")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "relay")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "relay" src)
  for (before,after) in [("= a0;", "= a1;"),("a1.data","a0.data"),("a1.len","a0.len")] do
    let definitions := a.product.unit.definitions.map (·.replace before after)
    if (Native.ViewC.Group.readGroup a.graph "relay" a.header.wrapper.target {a.product.unit with definitions}).isOk then
      throwError "accepted a changed descriptor assignment at {before}"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn mask(a:bytes, edit b:mutbytes, key n:word)
  xs := a
  ys := b
  for i in ..n
    x := xs[i]
    ys[i] = match key
      11 => x ^ 15
      7 => x & 240
      _ => x | 9")
  let worker ← IO.ofExcept (Native.Lowering.prepare input "mask" "vv_" false (boundary := .host))
  let unit ← IO.ofExcept worker.render
  unless (Objects.inspectProfiles worker "mask" unit).isOk do throwError "uncertified loan before a fitted map"

run_cmd
  let r : Request := {symbol := "vive_test"}
  for step in [1,2] do
    let input ← IO.ofExcept (Vive.Compiler.fromSource ("pub fn caller(edit dst:mutview<u8>, src:view<u8>, n:word):word
  i := 0
  while i < n
    dst[i] = src[i]
    i += " ++ toString step ++ "
  return n"))
    let g ← IO.ofExcept (Objects.specialize r input "caller")
    let worker ← IO.ofExcept (r.prepare g "caller")
    let raw ← IO.ofExcept (r.emit input "caller")
    let read := ObjectWorkers.inspect g worker.lowering "caller"
    let _ ← IO.ofExcept (read raw.unit)
    if step == 2 then
      let definitions := raw.unit.definitions.map (·.replace
        "if (s4 <= UINT64_C(18446744073709551613)) goto L6; goto L10;" "goto L6;")
      if (read {raw.unit with definitions}).isOk then throwError "accepted a missing overflow check on i += 2"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn two(edit a b:mutview<u16>) -> l:view<u16>@a, r:view<u16>@b
  return a, b")
  let r : Request := {symbol := "vive_two"}
  let graph ← IO.ofExcept (Objects.specialize r input "two")
  let worker ← IO.ofExcept (r.prepare graph "two")
  let raw ← IO.ofExcept (r.emit input "two")
  let accepts := fun unit => (Native.ObjectC.validate worker.lowering unit).isOk
  unless accepts raw.unit do throwError "uncertified descriptor loans"
  for field in [".len",".data",""] do
    let definitions := raw.unit.definitions.map (·.replace ("(*a0)" ++ field) ("(*a1)" ++ field))
    if accepts {raw.unit with definitions} then throwError "accepted another lender's descriptor"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn lookup(a b:&word[4], extra:view<word>, i:word):word
  xs := a[..]
  return xs[i] + b[i] + extra[0]")
  let r : Request := {symbol := "vive_lookup"}
  let graph ← IO.ofExcept (Objects.specialize r input "lookup")
  let worker ← IO.ofExcept (r.prepare graph "lookup")
  let raw ← IO.ofExcept (r.emit input "lookup")
  let accepts := fun unit => (Objects.inspectProfiles worker.lowering "lookup" unit).isOk
  unless accepts raw.unit do throwError "uncertified resident array loan"
  for other in ["(*a1).data, 4","(*a0).data, 3"] do
    let definitions := raw.unit.definitions.map (·.replace "(*a0).data, 4" other)
    if accepts {raw.unit with definitions} then throwError "accepted altered array extent or lender"

run_cmd
  for (n,old,new_) in [(1,"0","1"),(2,"i0","0")] do
    let src := s!"pub record Bands repr C left right:range<-80,80>[{n}] derive copy forget\n" ++
      "pub fn read(src:view<Bands>, i:word):i8\n  bands := src[i]\n  return i8(bands.left[0])"
    let input ← IO.ofExcept (Vive.Compiler.fromSource src)
    let r : Request := {symbol := "vive_read"}
    let graph ← IO.ofExcept (Objects.specialize r input "read")
    let worker ← IO.ofExcept (r.prepare graph "read")
    let raw ← IO.ofExcept (r.emit input "read")
    let accepts := fun unit => (Objects.inspectProfiles worker.lowering "read" unit).isOk
    unless accepts raw.unit do throwError "uncertified array validation"
    let at_ := fun i => "value.field_right.data[" ++ i ++ "]"
    let definitions := raw.unit.definitions.map (·.replace (at_ old) (at_ new_))
    if accepts {raw.unit with definitions} then throwError "accepted an altered array subscript"

run_cmd
  let input ← Vive.Compiler.load "../../core/tests/integration/object_views/access.vive"
  let root := "copy_pairs"
  let r : Request := {symbol := "vive_entry"}
  let graph ← IO.ofExcept (Objects.specialize r input root)
  let worker ← IO.ofExcept (r.prepare graph root)
  let raw ← IO.ofExcept (r.emit input root)
  let accepts := fun unit => (Objects.inspectProfiles worker.lowering root unit).isOk
  unless accepts raw.unit do throwError "uncertified pair store"
  for fast in [false,true] do
    let definitions := raw.unit.definitions.map fun text =>
      let bad := text.replace "sizeof(vv_obj_Pair) + 4" "sizeof(vv_obj_Pair) + 0"
      if bad == text then text else
        "#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n" ++
          (if fast then bad else text) ++ "\n#else\n" ++ (if fast then text else bad) ++ "\n#endif"
    if accepts {raw.unit with definitions} then
      throwError "accepted a shifted pair store in one optimization profile"
  for name in ["copy_frames","cut_store","window_method","lookup_pair","advance_stamp"] do
    let graph ← IO.ofExcept (Objects.specialize r input name)
    let worker ← IO.ofExcept (r.prepare graph name)
    let raw ← IO.ofExcept (r.emit input name)
    let read := ObjectExports.readArtifact graph worker.lowering name r.symbol
    discard <| IO.ofExcept (read (.ok raw))
    if name == "advance_stamp" then
      for (a,b) in [(".field_stamp <= ", ".field_stamp < "),(".field_stamp + ", ".field_stamp - ")] do
        let definitions := raw.unit.definitions.map (·.replace a b)
        if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
          throwError "accepted a different checked stamp update"
    if name == "lookup_pair" then
      let definitions := raw.unit.definitions.map (·.replace ".data[1] =" ".data[0] =")
      if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
        throwError "accepted a fixed array that writes the first element twice"
    if name == "window_method" then
      for (a,b) in [(".field_id = value;", ".field_id = (uint8_t)value;"),
                    ("(uint64_t)(((uint16_t)((*a0).field_id))", "(uint64_t)(((uint8_t)((*a0).field_id))"),
                    ("(*a0).field_tags.data", "(*a0).field_data.data")] do
        let definitions := raw.unit.definitions.map (·.replace a b)
        if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
          throwError "accepted a changed packet field access: {b}"
    if name == "cut_store" then
      let some q := graph.findProc? name | throwError "missing cut_store"
      let mut definitions := raw.unit.definitions
      for ins in q.code, pc in [:q.code.size] do
        let .step (.cmp ..) yes _ := ins | continue
        let label := Vive.C.label pc
        definitions := definitions.map (·.replace s!"{label}: goto {Vive.C.label yes};" s!"{label}: goto {label};")
      if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
        throwError "accepted a loop in place of a folded comparison"
  let doubled (n : Nat) :=
    let arg := fun size => ", UINT64_C(" ++ toString size ++ "))) {"
    (arg n, arg (2*n))
  for (name,changes) in [
      ("copy_span",[doubled 4]), ("copy_pairs",[doubled 8]),
      ("fill_pairs",[("value.field_right","value.field_left")]),
      ("pad_and_terminate",[(" = stop;"," = a2;")]),
      ("mark_run_end",[("const uint64_t value = a2;","const uint64_t value = a1;")]),
      ("fill_window",[("value = UINT64_C(2781021977)","value = UINT64_C(1)"),
        ("j * sizeof(uint32_t)","j + sizeof(uint32_t)"),
        (" <= (*a0).len ?"," >= (*a0).len ?"),
        ("const uint32_t value","const uint16_t value")])] do
    let graph ← IO.ofExcept (Objects.specialize r input name)
    let worker ← IO.ofExcept (r.prepare graph name)
    let raw ← IO.ofExcept (r.emit input name)
    let read := ObjectCopies.readArtifact graph worker.lowering name r.symbol
    let _ ← IO.ofExcept (read (.ok raw))
    for (before,after) in changes do
      let definitions := raw.unit.definitions.map (·.replace before after)
      if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
        throwError "accepted a modified {name} at {before}"

run_cmd
  let r : Request := {symbol := "vive_test"}
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn copy(edit dst:mutview<u8>, src:u8[], n:word):word
  for i in ..n
    dst[i] = src[i]
  dst[n] = src[n]
  return n +% 1")
  let graph ← IO.ofExcept (Objects.specialize r input "copy")
  let worker ← IO.ofExcept (r.prepare graph "copy")
  let raw ← IO.ofExcept (r.emit input "copy")
  let read := ObjectCopies.inspect graph worker.lowering "copy"
  let _ ← IO.ofExcept (read raw.unit)
  for (before,after_) in [(" - UINT64_C(1)) *"," - UINT64_C(2)) *"),
      ("(const uint8_t *)a1.data +","(const uint8_t *)(*a0).data +")] do
    let definitions := raw.unit.definitions.map (·.replace before after_)
    if (read {raw.unit with definitions}).isOk then
      throwError "accepted an incorrect final copy element at {before}"

run_cmd
  let r : Request := {symbol := "vive_test"}
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub fn paint(edit dst:mutview<u16>, n:word, value other:u16):word
  for i in ..n
    dst[i] = u16(value)
  return n")
  let graph ← IO.ofExcept (Objects.specialize r input "paint")
  let worker ← IO.ofExcept (r.prepare graph "paint")
  let raw ← IO.ofExcept (r.emit input "paint")
  let read := ObjectCopies.inspect graph worker.lowering "paint"
  let _ ← IO.ofExcept (read raw.unit)
  let definitions := raw.unit.definitions.map (·.replace "(uint16_t)((*a2))" "(uint8_t)((*a2))")
  if (read {raw.unit with definitions}).isOk then throwError "fill narrowed the staged seed"

run_cmd
  -- Splicing can form a directive or hide it inside a block comment.
  let erase := "#un\\\r\ndef VV_IF_INVALID"
  let forms := Vive.C.Views.Runtime.guardDefinitions
  if (forms erase).isSome || forms ("/\\\n*\n" ++ erase ++ "\n*\\\r\n/") != some [] then
    throwError "incorrect guard after splicing C header lines"
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  for (version,localEntry) in [("201402L",false),("201703L",true)] do
    let env : Vive.C.Views.Runtime.Environment := ⟨[("__cplusplus",version)],fun _ => false⟩
    let some src := env.select header | throwError "unrecognized C++ header"
    let some entry := src.macros.lookup "VV_HEADER_ENTRY" | throwError "missing header entry"
    unless ((entry.splitOn "VIVE_INLINE_FN").length != 1) == localEntry do throwError "wrong entry for C++ {version}"
  unless (Vive.C.Scalar.Ordered.Span.inspect? header).isSome do throwError "unresolved strided span helper"
  unless (Vive.C.Scalar.Ordered.Trips.inspect? header).isSome do throwError "unresolved trip count helper"
  let skips := header.replace "if (distance % step)" "if (distance / step)"
  if (Vive.C.Scalar.Ordered.Trips.inspect? skips).isSome then throwError "accepted a skipped endpoint"
  let reversed := header.replace "(down ? first : extent - first - width)" "(down ? extent - first - width : first)"
  if (Vive.C.Scalar.Ordered.Span.inspect? reversed).isSome then throwError "accepted reversed span directions"
  let gcc : Vive.C.Views.Runtime.Environment := ⟨[("__GNUC__","13")],fun _ => true⟩
  let portable : Vive.C.Views.Runtime.Environment := ⟨[],fun _ => false⟩
  let accepts := fun env text => (Vive.C.Views.Runtime.active? env false text).isSome
  let changed := header.replace "!!(test), 0, 1.0" "!(test), 0, 1.0"
  unless accepts gcc header && accepts portable changed && !accepts gcc changed do
    throwError "wrong active host guard"
  if (Vive.C.Views.Runtime.inspect? false changed).isSome then throwError "accepted a reversed host guard"
  let twice := header.replace "VV_IF_INVALID(test) if (test)" "VV_IF_INVALID(test) if ((test),(test))"
  let shadow := header ++ "\n#define __builtin_expect_with_probability(t,x,p) (x)\n"
  if accepts portable twice || accepts gcc shadow || accepts gcc (header ++ "\n#undef VV_IF_INVALID\n") then
    throwError "accepted a duplicated, shadowed or missing host guard"
  for big in [false,true] do
    let order := if big then "4321" else "1234"
    let endian := [("__ORDER_LITTLE_ENDIAN__","1234"),("__ORDER_BIG_ENDIAN__","4321"),("__BYTE_ORDER__",order)]
    for exposed in [false,true] do
      for swap in [false,true] do
        let defs := [("__has_builtin","1"),("__clang__","1"),("__clang_major__","18")] ++ (if exposed then endian else [])
        let env : Vive.C.Views.Runtime.Environment := ⟨defs,fun _ => swap⟩
        let some rt := Vive.C.Views.Runtime.active? env big header | throwError "unrecognized byte macros"
        let want : Vive.C.ByteIO.Host := if exposed then ⟨some big,swap⟩ else ⟨none,false⟩
        unless rt.host = want do throwError "unexpected byte-order selection"
        let text := header.replace "__builtin_bswap##bits(value)" "(value)"
        if swap && exposed && (Vive.C.Views.Runtime.active? env big text).isSome then throwError "accepted a missing byte reversal"

  for clang in [false,true] do
    unless (Vive.C.Views.Runtime.inspect? clang header).isSome do throwError "unproved range helpers"
  unless Vive.C.Copying.Ordered.Checked header do throwError "unproved ordered copy"
  let crossed := header.replace "if (distance >= n)" "if (distance <= n)"
  if Vive.C.Copying.Ordered.Checked crossed then throwError "accepted overlapping ranges as disjoint"
  let larger := header.replace "VV_SMALL_COPY_BYTES = 64" "VV_SMALL_COPY_BYTES = 128"
  if Vive.C.Copying.Ordered.Checked larger then throwError "accepted a changed small copy limit"
  let stale := header.replace "dst + to, dst + from, count" "dst + to, src + from, count"
  if Vive.C.Copying.Ordered.Checked stale then throwError "read stale bytes in an overlapping copy"
  let wrongByte := header.replace "dst, src[first], n" "dst, src[0], n"
  if Vive.C.Copying.Ordered.Checked wrongByte then throwError "filled a backward copy from the wrong byte"
  for (from_,to_) in [("(0 - base)","(UINTPTR_MAX - base)"),("data ? room : 0","room"),
                       ("len <= vv_byte_capacity(data)","len < vv_byte_capacity(data)"),
                       ("vv_byte_capacity(data) / size","vv_byte_capacity(data) / alignment")] do
    if (Vive.C.Views.Runtime.inspect? true (header.replace from_ to_)).isSome then
      throwError "accepted changed host range expression '{to_}'"
  let wrongTail := header.replace "from = reverse ? n - count : 0" "from = reverse ? n - done : 0"
  if Vive.C.Copying.Ordered.Checked wrongTail then throwError "repeated the wrong suffix on the final copy"
  let altered := header.replace "y + tail - x < width" "y + tail - x <= width"
  if (Vive.C.Views.Runtime.inspect? false altered).isSome then throwError "accepted overlapping adjacent ranges"

  for wide in [false,true] do
    unless (Vive.C.Scalar.Header.Product.inspect wide header).isSome do throwError "unproved product helper"

run_cmd
  -- The first field is visible even if the second read refuses.
  -- Only the low bits of the second field reach the accumulator.
  let text ← IO.FS.readFile "../../core/bench/optimizer/strip-loops/prefix.vive"
  let src ← IO.ofExcept (Vive.Compiler.fromSource ((text.replace "u16" "u64").replace "add i i 2" "add i i 8"))
  let (graph,_) ← IO.ofExcept (src.prepareRoots "observe")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "observe" src (some true))
  let unit := a.product.unit
  let defs := unit.definitions.map (·.replace "lap * UINT64_C(8)" "lap * UINT64_C(4)")
  if (Native.ViewC.Group.readGroup a.graph "observe" a.header.wrapper.target {unit with definitions := defs}).isOk then
    throwError "accepted an incorrect byte stride in the counted copy"

run_cmd
  -- Both big-endian fields need only the last byte. With no laps
  -- the first return observes the full seed. The second return
  -- allows the sum to wrap in a narrower private word. Neither
  -- return reads the signed shift written over the temporary pair.
  let body := "pub proc entry in a:bytes b:bytes first:word limit:word seed:word out?:word ok = out err =
  locals i:word x:word y:word pair:word salt:word sum:word
  set i first
  set salt seed
  set sum seed
loop:
  le i limit -> body done
body:
  bytes.read x a i u32be ?
  bytes.read y b i u32be ?
  add pair x y
  add sum sum pair
  sar pair sum seed 32
  and sum sum 255
  add i i 4
  jump loop
done:
"
  for result in ["and out salt 255\n  add out out sum",
      "and out sum 255\n  and salt salt 255\n  add out out salt"] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource (body ++ "  " ++ result ++ "\n  return ok\nend\n"))
    let (graph,_) ← IO.ofExcept (src.prepareRoots "entry")
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "entry" src (some true))
    let unit := a.product.unit
    for (before,after_) in [("lap * UINT64_C(4)", "lap * UINT64_C(1)"), ("a0.data + offset) + 3", "a0.data + offset) + 2"),
        ("offset > a1.len - 4", "offset > a1.len - 1")] do
      let defs := unit.definitions.map (·.replace before after_)
      if (Native.ViewC.Group.readGroup a.graph "entry" a.header.wrapper.target {unit with definitions := defs}).isOk then
        throwError "accepted an incorrect address or extent in a shortened field"

run_cmd
  -- The fitted loop subtracts each pair from a private 32-bit
  -- accumulator. Its preheader must use the loop's actual limit.
  let src ← IO.ofExcept (Vive.Compiler.fromSource "pub proc entry in data:bytes right:bytes count:word seed:word out?:word ok = out err =
  locals i:word v:word y:word sum:word
  set i 0
  set sum seed
loop:
  lt i count -> body done
body:
  bytes.read v data i u8 ?
  bytes.read y right i u8 ?
  add v v y
  sub sum sum v
  add i i 1
  jump loop
done:
  sar out sum seed 32
  return ok
end
")
  let (graph,_) ← IO.ofExcept (src.prepareRoots "entry")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "entry" src (some true))
  let unit := a.product.unit
  let defs := unit.definitions.map (·.replace "a2 > s5 ? a2 - s5" "a3 > s5 ? a3 - s5")
  if (Native.ViewC.Group.readGroup a.graph "entry" a.header.wrapper.target {unit with definitions := defs}).isOk then
    throwError "accepted the seed as the trip limit"

run_cmd
  -- The accumulator can wrap a full word while the final signed
  -- shift observes its low 32 bits. A second client observes the
  -- high bits on one exit and needs a full-width object there.
  let input ← Vive.Compiler.load "../../core/bench/optimizer/word-narrow/accumulators.vive"
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "accumulate" (profile := some false))
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "observe_high")
  let unit := a.product.unit
  let defs := unit.definitions.map (·.replace "uint64_t s4;" "uint32_t s4;")
  if (Native.ViewC.Group.readGroup a.graph "observe_high" a.header.wrapper.target {unit with definitions := defs}).isOk then
    throwError "discarded high bits used on the full-word exit"

run_cmd
  let fills ← Vive.Compiler.load "../../core/tests/integration/ordered_loops/transfers.vive"
  -- The accumulator mixes IEEE arithmetic with overlapping byte stores.
  let name := "strided_f32"
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) fills name (profile:=some false))
  let unit := a.product.unit
  let w := a.header.wrapper
  let sub := unit.definitions.map (·.replace " + VV_IEEE_EVAL(vv_ieee_f32(" " - VV_IEEE_EVAL(vv_ieee_f32(")
  if (Native.ViewC.Group.readGroup a.graph name w.target {unit with definitions:=sub}).isOk then
    throwError "accepted a subtracting float accumulator"
  let h : ABI.Caller := ⟨fun _ => 16,[.view ⟨some ⟨0,0⟩,4⟩,.word 0,.word 1,.word 0,.word 0x3f800000],fun _ => none,false⟩
  let heap := #[ByteArray.mk #[0,0,0x80,0x3f]]
  let run := fun ctrl => ABI.call unit.definitions w .specified 40 h heap (control := ctrl)
  let .returned (.flag true) ok := run true | throwError "refused the admitted thread"
  let .returned (.flag false) bad := run false | throwError "missed IEEE refusal before worker entry"
  unless ok[0]!.data == #[0,0,0,0x40] && bad[0]!.data == heap[0]!.data do throwError "wrong IEEE edit"

run_cmd
  -- A numerical handler and a foreign observer share the state of a
  -- reduction over little-endian bytes. Check its actual C formula.
  let input ← Vive.Compiler.load "../../core/tests/integration/ambient_region/energy.vive"
  let name := "watched_energy"
  let (p,_) ← IO.ofExcept (input.prepareRoots name)
  let r := request false
  let prod := (← IO.ofExcept (Authority.inspect r input p name)).product
  let lower := (← IO.ofExcept (r.prepare p name)).lowering
  let read := fun raw => Vive.Compiler.Rendered.Views.Providers.read r p lower.graph name
    (Vive.Compiler.Rendered.Views.Profile.output (some false) (.ok raw)) (Vive.Compiler.Optimization.choices lower) .ambient
  discard <| IO.ofExcept (read prod)
  let wrong := prod.unit.definitions.map (·.replace "x1 * x1" "x0 * x1")
  if (read {prod with unit := {prod.unit with definitions := wrong}}).isOk then
    throwError "accepted the wrong operand in the numerical provider"


open Vive.C.Views in
run_cmd do
  let some ts := Vive.C.Scalar.Lexer.tokenize "vv_arg_address(VV_LITERAL(uint32_t){ (*a0) })" | throwError "missing word literal tokens"
  let some (arg,[]) := Call.Parser.operand ts | throwError "unrecognized temporary pointer"
  let v : Variable := ⟨"a0",⟨.word,true⟩,true,none⟩
  let some r := arg.route [v] v | throwError "unresolved initial word"
  unless r.slot == 0 && !r.writes do throwError "unexpected writeback into the temporary source"
  if (arg.route [v] {v with word32:=false}).isSome then throwError "accepted a temporary with the wrong formal width"

run_cmd
  let input ← Vive.Compiler.load "../../core/tests/integration/ambient_region/energy.vive"
  let name := "seeded_energy"
  let (p,_) ← IO.ofExcept (input.prepareRoots name)
  let r := request false
  let prod := (← IO.ofExcept (Authority.inspect r input p name)).product
  let lower := (← IO.ofExcept (r.prepare p name)).lowering
  let selected := Vive.Compiler.Rendered.Views.Arithmetic.emit false (some false) (.ok prod)
  let _ ← IO.ofExcept (Vive.Compiler.Rendered.Views.Providers.read r p lower.graph name selected (Vive.Compiler.Optimization.choices lower) .ambient)
  let region := fun (t : String) => (t.splitOn "_region_data(").length > 1
  let active ← IO.ofExcept (Vive.Compiler.Rendered.Views.Arithmetic.emit true (some false) (.ok prod))
  let inactive ← IO.ofExcept selected
  unless active.unit.definitions.any region && !inactive.unit.definitions.any region do
    throwError "incorrect region selection for the energy reduction"
  let symbol := lower.toModule.symbol "add_energy"
  let some e := Vive.C.Views.Region.locate active.unit symbol | throwError "missing active energy helper"
  let d := e.kernel.data
  unless d.expr == .binary .add (.input 0) (.binary .mul (.input 1) (.input 1)) do
    throwError "incorrect energy expression"
  let changed := active.unit.definitions.map (·.replace "preceding > v11 / UINT64_C(4)" "preceding > v11 / UINT64_C(3)")
  if (Vive.C.Views.Region.locate {active.unit with definitions:=changed} symbol).isSome then
    throwError "accepted a shape check built with a different stride"
  let verify := fun (unit : Vive.C.TranslationUnit) => Native.ViewC.Region.inspect p "add_energy" symbol unit
  discard <| IO.ofExcept (verify active.unit)
  let terms := active.unit.definitions.map (·.replace "(v4 + (v5 * v5))" "(v4 + (v4 * v5))")
  if (verify {active.unit with definitions:=terms}).isOk then
    throwError "accepted the wrong operand in an active energy reduction"
  let public_ := fun (unit : Vive.C.TranslationUnit) =>
    Vive.Compiler.Rendered.Views.Region.read r p lower.graph name (.ok {active with unit})
      (Vive.Compiler.Optimization.choices lower)
  discard <| IO.ofExcept (public_ active.unit)
  let hot ← IO.ofExcept (Vive.Compiler.Rendered.Views.Arithmetic.emit true (some true) (.ok prod))
  discard <| IO.ofExcept (public_ hot.unit)
  let ordinary := active.unit.definitions.map (·.replace "s9 + UINT64_C(1)" "s9 + UINT64_C(2)")
  if (public_ {active.unit with definitions:=ordinary}).isOk then
    throwError "accepted a skipped sample in the fallback after shape refusal"

run_cmd
  -- Reused addresses must fit every cell. The product in the last
  -- worker already exceeds 32 bits at index one, but only its low bits
  -- reach the result and no later motion equation needs the full copy.
  let alias := fun (inputs : String) => s!"pub fn entry(edit dst:mutbytes, first stop skip:word) -> mark:word ! mark
  mark = 0
  for i, set mark place other place result in {inputs} where i != skip
    result = (mark +% other) & 65535
"
  let product := "pub fn entry(src:bytes, skip:word) -> out:word
  acc := 0
  for i, a in src where i != skip
    acc = acc +% a +% (i *% 4294967299)
  out = acc & 65535
"
  for (code,before,after_) in [
      (alias "dst.u32be dst.u32le dst.u32be", "_motion_word_0 += UINT64_C(4)", "_motion_word_0 += UINT64_C(8)"),
      (alias "dst.u24be dst.u64le dst.u24le over first..stop", "a0.len / UINT64_C(8)", "a0.len / UINT64_C(3)"),
      (product, "_motion_word_0 += UINT64_C(4294967299)", "_motion_word_0 += UINT64_C(4)")] do
    let src ← IO.ofExcept (Vive.Compiler.fromSource code)
    let (graph,_) ← IO.ofExcept (src.prepareRoots "entry")
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "entry" src (some true))
    let u := a.product.unit
    let defs := u.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup a.graph "entry" a.header.wrapper.target {u with definitions := defs}).isOk then
      throwError "accepted {after_} instead of {before}"

run_cmd
  -- The innermost traversal reuses two outer induction variables
  -- and their sum while reading and writing overlapping byte ranges.
  let input ← Vive.Compiler.load "../../core/tests/integration/loop_affine/rank.vive"
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "rank_flow" (profile := some true))
  let u := a.product.unit
  let wrong := u.definitions.map (·.replace "L5_motion_word_0 + L5_motion_word_1" "L5_motion_word_0 + L5_motion_word_0")
  if (Native.ViewC.Group.readGroup a.graph "rank_flow" a.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a cached index with the wrong induction variable"

  -- Either branch increments the same base before the latch.
  let source ← Vive.Compiler.load "../../core/tests/integration/loop_plans/motion.vive"
  let first ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) source "peeled" (profile := some true))
  let u := first.product.unit
  let omitted := u.definitions.map (·.replace "goto L2_motion_first_2;" "goto L2_motion_first_3;")
  if (Native.ViewC.Group.readGroup first.graph "peeled" first.header.wrapper.target {u with definitions := omitted}).isOk then
    throwError "accepted the peeled loop without its first guarded load"
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) source "chase" (profile := some true))
  let u := a.product.unit
  let wrong := u.definitions.map (·.replace "+= UINT64_C(17);" "+= UINT64_C(16);")
  if (Native.ViewC.Group.readGroup a.graph "chase" a.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted the wrong affine increment on a backedge"

run_cmd
  -- The nested shape check protects both the packed sample loads and
  -- each write to the mutable result view. Inspect both byte orders.
  let input ← Vive.Compiler.load "../../core/tests/integration/ambient_region/energy.vive"
  let r := request false
  for (name,order) in [("energy",false),("network_energy",true)] do
    let (p,_) ← IO.ofExcept (input.prepareRoots name)
    let prod := (← IO.ofExcept (Authority.inspect r input p name)).product
    let lower := (← IO.ofExcept (r.prepare p name)).lowering
    let active ← IO.ofExcept (Vive.Compiler.Rendered.Views.Arithmetic.emit true (some false) (.ok prod))
    let verify := Native.ViewC.Region.Matrix.inspect p name (lower.toModule.symbol name)
    let e ← IO.ofExcept (verify active.unit)
    let k := e.entry.kernel
    unless k.inputBig == order && k.outputBig == order do throwError "different matrix byte order"
    unless k.shape.ready ⟨2,3,48,16⟩ && k.shape.ready ⟨2,0,0,16⟩ &&
        !k.shape.ready ⟨2,3,47,16⟩ && !k.shape.ready ⟨2,3,48,15⟩ do
      throwError "incorrect extent for the matrix energy loops"
    let capture := fun i : Nat => s!"= v{i};\nv{k.geometry.dest} ="
    let wrong := active.unit.definitions.map (·.replace (capture k.geometry.row) (capture k.geometry.position))
    if (verify {active.unit with definitions := wrong}).isOk then
      throwError "accepted the sample index as the output row"
    for fast in [false,true] do
      let chosen := Vive.Compiler.Rendered.Views.Arithmetic.emit true (some fast) (.ok prod)
      let _ ← IO.ofExcept (Vive.Compiler.Rendered.Views.Region.read r p lower.graph name chosen (Vive.Compiler.Optimization.choices lower))

open Vive.Compiler in
run_cmd do
  -- Both the literal-first scale and the shifted little-endian
  -- stream feed a reduction with a captured floating parameter.
  let sample := "places: word
arithmetic wrapping
ambient fn dot = f64.region_expr x0 + x1*x2 - x3
fn shifted src:bytes start stop, bias:f64 -> out
  let acc x y next:f64
  fp.from_bits acc 0
  for i in start..stop
    a := src.u64be[@8 * i]?
    b := src.u64le[@(i - start) * 8]?
    fp.from_bits x a
    fp.from_bits y b
    invoke dot acc x y bias next ?
    acc = next
    drop next
  fp.bits out acc
pub fn exercise src:bytes start stop raw -> out
  let bias:f64
  fp.from_bits bias raw
  invoke shifted src start stop bias out ?
"
  let input ← IO.ofExcept (fromSource sample)
  let name := "exercise"
  let (p,_) ← IO.ofExcept (input.prepareRoots name)
  let r : Rendered.Request := {symbol := "vive_entry"}
  let prod := (← IO.ofExcept (Rendered.Authority.inspect r input p name)).product
  let lower := (← IO.ofExcept (r.prepare p name)).lowering
  let active ← IO.ofExcept (Rendered.Views.Arithmetic.emit true (some false) (.ok prod))
  discard <| IO.ofExcept (Native.ViewC.Region.inspect p "shifted" (lower.toModule.symbol "shifted") active.unit)
  discard <| IO.ofExcept (Rendered.Views.Region.read r p lower.graph name (.ok active) (Optimization.choices lower))

open Vive.Compiler in
run_cmd do
  let input ← load "../../core/tests/integration/ambient_region/energy.vive"
  let r := request false
  for name in ["ordered_energy","network_ordered_energy"] do
    let (p,_) ← IO.ofExcept (input.prepareRoots name)
    let prod := (← IO.ofExcept (Rendered.Authority.inspect r input p name)).product
    let lower := (← IO.ofExcept (r.prepare p name)).lowering
    for speed in [false,true] do
      let unit ← IO.ofExcept (Rendered.Views.Arithmetic.emit true (some speed) (.ok prod))
      let read := fun definitions => Rendered.Views.Region.read r p lower.graph name
        (.ok {unit with unit := {unit.unit with definitions}}) (Optimization.choices lower)
      let defs := unit.unit.definitions
      discard <| IO.ofExcept (read defs)
      let some e := Vive.C.Views.Region.route unit.unit (lower.toModule.symbol name) | throwError "missing ordered helper"
      let .rows kernel (some postlude) := e.routine | throwError "missing ordered postlude"
      let some q := p.findProc? name | throwError "missing source root"
      let some _ := Native.ViewC.Region.Ordered.validate kernel postlude p q | throwError "wrong source postlude"
      let check := s!"s{postlude.cursor} <= UINT64_C({(UInt64.size - 1) / 8})"
      if (read (defs.map (·.replace check "UINT64_C(0) <= UINT64_C(0)"))).isOk then
        throwError "accepted an unchecked product outside the fitted loop"
      let reorder := defs.map (·.replace "vectorize(disable)" "vectorize(enable)")
      if (read reorder).isOk then throwError "accepted a directive enabling loop vectorization"
      let later := defs.map (·.replace "p1)[UINT64_C(0)] =" "p1)[UINT64_C(1)] =")
      if (read later).isOk then throwError "accepted a postlude updating the second row"

