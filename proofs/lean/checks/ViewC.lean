-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Renderer.Header.Input
import Vive.C.Copying.Fill
import Vive.Core.Native.ObjectC.Machine.Literals
import Vive.Compiler.Rendered.Objects
import Vive.Compiler.Rendered.ObjectCopies
import ViveProofs.Renderer.Views
import ViveProofs.Exports.BytePrefix
import ViveProofs.Optimization.BitDemand
import ViveProofs.Supplied

open ViveProofs.Renderer.Views Vive.Compiler.Rendered Vive.Core

private def request (value : Bool) : Request :=
  {symbol := "vive_bytes", options := {valueRoots := if value then ["vive_bytes"] else []}}

run_cmd do
  let root := "byte_prefix_word"
  let origin ← Vive.Compiler.load "../../core/std/byte_io.vive"
  let (graph,_) ← IO.ofExcept (origin.prepareRoots root)
  for style in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request style) graph root origin)
    let some _ := ViveProofs.Libraries.Authored.ByteFields.Prefix.check? graph a.original
      | throwError "incorrect padded prefix in the exported worker"

run_cmd do
  -- The scalar arm at ordinal zero copies the byte. Nonzero
  -- starts subtract from the incoming word before masking.
  let scan := "places: word
fn differences edit bytes_:mutbytes first stop seed =>
  carry = seed
  for i in first..stop
    value = bytes_[i]
    carry = if i then (carry -% value) & 255 else value
    bytes_[i] = carry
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
  -- The copied loop captures the XOR once and increments its
  -- private byte address. A short final field still refuses.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "proc lanes in slots:mutbytes base:word planes:word seed:word ok = err =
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
  -- Only the low 16 quotient bits survive. The divisor still
  -- needs all 64 bits, including for the zero check.
  let source ← IO.ofExcept (Vive.Compiler.fromSource "fn low_quotient(data:bytes, x y:word) -> out:word
  return ((x / y) & 65535) ^ data.len")
  for mode in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) source "low_quotient")
    let wrong := a.product.unit.definitions.map (·.replace "d = a2;" "d = (uint32_t)a2;")
    if (Native.ViewC.Group.readGroup a.graph "low_quotient" a.header.wrapper.target {a.product.unit with definitions := wrong}).isOk then
      throwError "accepted a quotient with its divisor truncated before the zero test"

run_cmd
  -- With five trips and one accessible byte, a zero word step
  -- would enable the flag past the end of the input.
  let source ← Vive.Compiler.load "../../core/bench/byte-windows/borrowed.vive"
  let root := "scanned_state"
  let (graph,_) ← IO.ofExcept (source.prepareRoots root)
  for mode in [false,true] do
    let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) graph root (origin := source) (profile := some true))
    let wrong := hot.product.unit.definitions.map (·.replace "UINT64_C(0), false, UINT64_C(1));" "UINT64_C(0), false, UINT64_C(0));")
    if (Native.ViewC.Group.readGroup hot.graph root hot.header.wrapper.target {hot.product.unit with definitions := wrong}).isOk then
      throwError "accepted a hoisted flag with a constant address for a moving load"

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
  let (p,_) ← IO.ofExcept (src.prepareRoots "byte_find")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) p "byte_find" (origin:=src) (profile := some true))
  let u := hot.product.unit
  -- The leading-byte test consumes one byte of the memchr range.
  let wrong := u.definitions.map (·.replace ",count-1); if (hit)" ",count); if (hit)")
  if (Native.ViewC.Group.readGroup hot.graph "byte_find" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a search reaching past the view"

run_cmd
  -- A destination ahead of its source can read bytes from prior
  -- writes, so changing the helper's direction changes the result.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "proc copy in data:mutbytes src:word dst:word n:word out?:word ok = out err =
  locals i:word read:word write:word value:word
  set i 0
  set value 0
head:
  lt i n else done
  add read src i
  add write dst i
  bytes.load value data read ?
  bytes.store data write value ?
  add i i 1
  jump head
done:
  set out value
  return ok
end")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) input "copy" (profile := some true))
  let u := hot.product.unit
  let wrong := u.definitions.map (·.replace "(size_t)(skip * 1), 1, false" "(size_t)(skip * 1), 1, true")
  if (Native.ViewC.Group.readGroup hot.graph "copy" hot.header.wrapper.target {u with definitions := wrong}).isOk then
    throwError "accepted a backwards prefix in a forward overlap"

run_cmd
  -- A short view can refuse after several complete groups. An
  -- earlier high byte ends the scalar loop before that refusal.
  let input ← IO.ofExcept (Vive.Compiler.fromSource "fn prefix data:bytes first stop:word -> count:word
  i = first
  head:
  guard i < stop else done
  guard data[i] < 133 else done
  i +%= 1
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
  let (graph,_) ← IO.ofExcept (source.prepareRoots "lane2be")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "lane2be" (origin := source) (profile := some true))
  let reversed := hot.product.unit.definitions.map (·.replace "const size_t lane = 1 - (a2 >> 3)" "const size_t lane = (a2 >> 3)")
  if (Native.ViewC.Group.readGroup hot.graph "lane2be" hot.header.wrapper.target {hot.product.unit with definitions := reversed}).isOk then
    throwError "accepted a little-endian lane index in a big-endian map"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "private fn last(frame:bytes) -> value:word = word(frame[frame.len - 1])
fn marker(frame:bytes, tail index:word) -> value:word
  if tail return last(frame)?
  return word(frame[index])
fn route(frame:bytes, tail index:word) -> value:word
  if tail > 1
    v = 0
    for i in ..frame.len
      v = (v <<% 3) ^ word(frame[i])
    return v
  return marker(..)?
fn head(frame:bytes) -> value:word
  first := route(frame, 0, 0)?
  return first + route(frame, 0, 1)?
fn both(frame:bytes, tail:word) -> value:word
  first := route(frame, 0, 0)?
  return first + marker(frame, tail, 1)?")
  for root in ["head","route","marker","both"] do
    let (graph,_) ← IO.ofExcept (input.prepareRoots root)
    let checked ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph root (origin := input))
    if (checked.graph.findProc? "last").isSome != (root != "head") then
      throwError "incorrect specialization of public byte selector in {root}"

run_cmd
  -- Adding a common sign mask must not hide the two smaller workers.
  -- The subtraction and division paths cost too much to keep both copies.
  for sign in ["mask","0x80000000"] do
    for (ops,count) in [("0 1",2),("2 3",0)] do
      let input ← IO.ofExcept <| Vive.Compiler.fromSource s!"places: word
arithmetic wrapping

fn apply op a b sign -> bits
  x := f32.from_bits(a)?
  y := f32.from_bits(b)?
  if op == 0 return (x + y).bits
  if op == 1 return (x * y).bits
  if op == 2 return (x - y).bits ^ sign
  if op == 3 return (x / y).bits ^ sign
  fail

fn rows edit bank:mutbytes values:bytes mode mask
  static for op in [{ops}]
    if mode == op
      for i in ..(bank.len / 4)
        at = 4 * i
        a = bank.u32le[at]
        b = values.u32le[at]
        bank.u32le[at] = apply(op a b {sign})?.low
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

proc direct in a?:word ok a err a
  set a 1
  call pick a -> done done
done:
  return ok
end

proc joined in a?:word b?:word ok a b err a b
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
    "fn same(a b:view<i16>) -> ok:word = a == b")
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input "same")
  let worker ← IO.ofExcept (r.prepare g "same")
  let raw ← IO.ofExcept (r.emit input "same")
  let read := ObjectExports.readArtifact g worker.lowering "same" r.symbol
  let _ ← IO.ofExcept (read (.ok raw))
  for (before,after) in [("p0, n0, sizeof *p0", "p0, n1, sizeof *p0"), ("== 0); goto", "!= 0); goto")] do
    let definitions := raw.unit.definitions.map (·.replace before after)
    if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
      throwError "accepted the wrong element count or comparison result"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "fn matches(data signature:bytes) -> same:word = data[..signature.len] == signature")
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input "matches")
  let worker ← IO.ofExcept (r.prepare g "matches")
  let raw ← IO.ofExcept (r.emit input "matches")
  let read := ObjectExports.readArtifact g worker.lowering "matches" r.symbol
  let _ ← IO.ofExcept (read (.ok raw))
  let definitions := raw.unit.definitions.map (·.replace "a0.len ||" "a1.len ||")
  if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
    throwError "accepted the wrong window bound"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "record Row repr C data:u8[4] derive copy forget
private fn change(rows:mutview<Row>, i:word) -> offset:word
  rows[0].data[0] = 9
  return i
fn read_field(bytes:mutbytes, i:word) -> old:word
  let rows:mutview<Row>
  view.open rows bytes 0 1 ?
  return rows[0].data.u16be[change(rows,i)?]")
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input "read_field")
  let worker ← IO.ofExcept (r.prepare g "read_field")
  let raw ← IO.ofExcept (r.emit input "read_field")
  let read := ObjectExports.readArtifact g worker.lowering "read_field" r.symbol
  let _ ← IO.ofExcept (read (.ok raw))
  for (before,after) in [("const uint8_t *)","const uint16_t *)"), (".len - 2)",".len - 1)")] do
    let definitions := raw.unit.definitions.map (·.replace before after)
    if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
      throwError "accepted a changed address or bound in the octet slice"

run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "fn markers(data:bytes)\n  guard data[..2] == \"X\\0\"\n  guard data[2,2] == \"Y\\0\"")
  let root := "markers"
  let r : Request := {symbol := "vive_entry"}
  let g ← IO.ofExcept (Objects.specialize r input root)
  let worker ← IO.ofExcept (r.prepare g root)
  let raw ← IO.ofExcept (r.emit input root)
  let read := Native.ObjectC.Machine.Literals.inspect g root (worker.lowering.toModule.symbol root)
  unless (read raw.unit).isSome do throwError "uncertified marker comparison"
  let definitions := raw.unit.definitions.map fun text =>
    ((text.replace "\\130\\000" "@").replace "\\131\\000" "\\130\\000").replace "@" "\\131\\000"
  if (read {raw.unit with definitions}).isSome then throwError "accepted exchanged byte literals"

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
  -- A padded record still takes the ordered path after opening a slice.
  let name := "copy_frames"
  let graph ← IO.ofExcept (Objects.specialize r input name)
  let worker ← IO.ofExcept (r.prepare graph name)
  let raw ← IO.ofExcept (r.emit input name)
  let _ ← IO.ofExcept (ObjectExports.readArtifact graph worker.lowering name r.symbol (.ok raw))
  for (name,width) in [("copy_span",4),("copy_pairs",8),("fill_pairs",8)] do
    let graph ← IO.ofExcept (Objects.specialize r input name)
    let worker ← IO.ofExcept (r.prepare graph name)
    let raw ← IO.ofExcept (r.emit input name)
    let read := ObjectCopies.readArtifact graph worker.lowering name r.symbol
    let _ ← IO.ofExcept (read (.ok raw))
    let argument := fun (n : Nat) => ", UINT64_C(" ++ toString n ++ "))) {"
    let definitions := raw.unit.definitions.map (·.replace (argument width) (argument (2*width)))
    let wrong := {raw with unit := {raw.unit with definitions}}
    if (read (.ok wrong)).isOk then throwError "accepted {name} at twice the element width"

  let name := "fill_window"
  let graph ← IO.ofExcept (Objects.specialize r input name)
  let worker ← IO.ofExcept (r.prepare graph name)
  let raw ← IO.ofExcept (r.emit input name)
  let read := ObjectCopies.readArtifact graph worker.lowering name r.symbol
  let _ ← IO.ofExcept (read (.ok raw))
  for (before,after) in [
      ("value = UINT64_C(2781021977)", "value = UINT64_C(1)"),
      ("j * sizeof(value)", "j + sizeof(value)"),
      ("SIZE_MAX / sizeof(uint32_t)", "SIZE_MAX / sizeof(uint16_t)")] do
    let definitions := raw.unit.definitions.map (·.replace before after)
    if (read (.ok {raw with unit := {raw.unit with definitions}})).isOk then
      throwError "accepted a modified literal fill at {before}"

run_cmd
  let header ← ViveProofs.Renderer.Header.readRuntime "../../core/runtime"
  for (version,localEntry) in [("201402L",false),("201703L",true)] do
    let env : Vive.C.Views.Runtime.Environment := ⟨[("__cplusplus",version)],fun _ => false⟩
    let some src := env.select header | throwError "unrecognized C++ header"
    let some entry := src.macros.lookup "VV_HEADER_ENTRY" | throwError "missing header entry"
    unless ((entry.splitOn "VIVE_INLINE_FN").length != 1) == localEntry do throwError "wrong entry for C++ {version}"
  unless decide (Vive.C.Copying.FillChecked header) do throwError "unresolved uniform fill helper"
  let ignoresTail := header.replace "(diff | (tail ^ pattern)) == 0" "diff == 0"
  if decide (Vive.C.Copying.FillChecked ignoresTail) then throwError "accepted an unchecked fill tail"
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
    unless Vive.C.Copying.Ordered.Checked clang header do throwError "unproved ordered copy"
  let larger := header.replace "VV_SMALL_COPY_BYTES = 64" "VV_SMALL_COPY_BYTES = 128"
  if Vive.C.Copying.Ordered.Checked true larger then throwError "accepted a changed small copy limit"
  let stale := header.replace "dst + to, dst + from, count" "dst + to, src + from, count"
  if Vive.C.Copying.Ordered.Checked true stale then throwError "read stale bytes in an overlapping copy"
  for (from_,to_) in [("(0 - base)","(UINTPTR_MAX - base)"),("data ? room : 0","room"),
                       ("len <= vv_byte_capacity(data)","len < vv_byte_capacity(data)"),
                       ("vv_byte_capacity(data) / size","vv_byte_capacity(data) / alignment")] do
    if (Vive.C.Views.Runtime.inspect? true (header.replace from_ to_)).isSome then
      throwError "accepted changed host range expression '{to_}'"
  let wrongTail := header.replace "from = reverse ? n - count : 0" "from = reverse ? n - done : 0"
  if Vive.C.Copying.Ordered.Checked false wrongTail then throwError "repeated the wrong suffix on the final copy"
  let altered := header.replace "y + tail - x < width" "y + tail - x <= width"
  if (Vive.C.Views.Runtime.inspect? false altered).isSome then throwError "accepted overlapping adjacent ranges"

  -- The captured validator scans Unicode scalars in eight-byte blocks.
  let text ← ViveProofs.Supplied.Snapshot.load "../../surface/std/utf8.vive" "../../core/std/utf8.vive"
  for op in Reference.Library.UTF8.Operation.all do
    for mode in [false,true] do
      discard <| IO.ofExcept (Services.UTF8.certify text op.name (request mode) op)

  -- These two C functions form both directions of a field round trip.
  let be ← ViveProofs.Supplied.Snapshot.loadSurface "../../surface/std/be.vive"
  for op in Reference.Library.Endian.Operation.all do
    for mode in [false,true] do
      discard <| IO.ofExcept (Services.Endian.certify be op.name (request mode) .big op)

  -- The complete emitted text selects a loop with macros. The
  -- size and unoptimized branches retain the scalar worker.
  let le ← ViveProofs.Supplied.Snapshot.loadSurface "../../surface/std/le.vive"
  for op in Reference.Library.Endian.Operation.all do
    for mode in [false,true] do
      for speed in [false,true] do
        discard <| IO.ofExcept (Services.Endian.certify le op.name (request mode) .little op (some speed))
  let fast ← IO.ofExcept (Services.Endian.certify le "read" (request true) .little .read (some true))
  -- A different stride corrupts the second and subsequent bytes.
  let shifted := fast.code.product.unit.definitions.map (·.replace "+= UINT64_C(8);" "+= UINT64_C(7);")
  let changed := {fast.code.product.unit with definitions := shifted}
  if (Native.ViewC.Group.readGroup fast.code.graph "read" fast.code.header.wrapper.target changed).isOk then
    throwError "accepted the wrong stride for a cached bit position"
  let writer ← IO.ofExcept (Services.Endian.certify le "write" (request true) .little .write (some true))
  let defs := writer.code.product.unit.definitions.map (·.replace "= aff_column;" "= 0;")
  let bad := {writer.code.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup writer.code.graph "write" writer.code.header.wrapper.target bad).isOk then
    throwError "accepted a loop that writes each byte at the first column"

  for wide in [false,true] do
    unless (Vive.C.Scalar.Header.Product.inspect wide header).isSome do throwError "unproved product helper"
  let varint ← Vive.Source.load "../../surface/tests/algorithms/storage-uvarint/source.vive"
  discard <| IO.ofExcept (Document.certifyFiles varint "window" (request false) (profile := some false))
  let hot ← IO.ofExcept (Document.certifyFiles varint "window" (request false) (profile := some true))
  -- A premature return in the speed profile's copied loop would
  -- corrupt long keys while preserving every fallback instruction.
  let mutate := fun text : String => String.intercalate "\n" ((text.splitOn "\n").map fun line =>
    if (line.splitOn "_ordered_").length > 1 && (line.splitOn ".data[").length > 1 then (line.splitOn ":").head! ++ ": return false;" else line)
  let changed := {hot.code.product.unit with definitions := hot.code.product.unit.definitions.map mutate}
  if (Native.ViewC.Group.readGroup hot.code.graph "window" hot.code.header.wrapper.target changed).isOk then
    throwError "accepted a copied loop that refuses every long key"

  -- The fallback backedge repeats the checked body. Entering
  -- the bounded copy here would bypass the two extent checks.
  let swap ← Vive.Compiler.load "../../core/bench/byte-windows/split-at.vive"
  let exchange ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) swap "swap_after" (profile := some true))
  let edges := exchange.image.all.findSome? fun f => f.worker.blocks.findSome? fun (_,op) =>
    match op with | .bounded b => some b.edges | _ => none
  let some e := edges | throwError "missing exchange dispatch"
  let jump := fun dst => "goto " ++ dst ++ ";"
  let defs := exchange.product.unit.definitions.map (·.replace (jump e.no) (jump e.yes))
  let bypass := {exchange.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup exchange.graph "swap_after" exchange.header.wrapper.target bypass).isOk then
    throwError "accepted an unguarded entry to a bounded copy"

  -- The capacity guard permits the fast body when its view is
  -- large enough. The source can still refuse after several edits
  -- when the next counter exceeds its declared domain.
  let prefix_ ← Vive.Source.load "../../surface/tests/control-flow/direct-conditions/source.vive"
  discard <| IO.ofExcept (Document.certifyFiles prefix_ "partial" (request true) (profile := some true))

  -- Four calls share a helper whose shifted 32-bit locals are
  -- justified by the field widths supplied by every caller.
  let base64 ← Vive.Compiler.load "../../core/std/base64.vive"
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) base64 "base64_encode_four")

  -- The range version tests stop <= length once. Each loop
  -- iteration loads start and then chases the byte it just read.
  let loops ← Vive.Compiler.load "../../core/bench/optimizer/byte-loops/loops.vive"
  let chase ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) loops "chase_range")
  let defs := chase.product.unit.definitions.map (·.replace "if (a2 <= a0.len) return" "if ((*a1) <= a0.len) return")
  let altered := {chase.product.unit with definitions := defs}
  if (Native.ViewC.Group.inspect chase.graph "chase_range" chase.header.wrapper.target altered).isOk then
    throwError "accepted a range version with a different loop limit"

  -- The adjacent slices reach the fused copy through a nested call.
  let copy ← Vive.Compiler.load "../../core/bench/byte-copy/copy.vive"
  let (graph,_) ← IO.ofExcept (copy.prepareRoots "copy_adjacent")
  let hot ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) graph "copy_adjacent" (origin := copy) (profile := some true))
  let broken := hot.product.unit.definitions.map (·.replace "vv_copy_disjoint(a1.data, a0.data," "vv_copy_disjoint(a1.data, a1.data,")
  if (Native.ViewC.Group.readGroup hot.graph "copy_adjacent" hot.header.wrapper.target {hot.product.unit with definitions := broken}).isOk then
    throwError "accepted a fused copy that reads from its destination"

  -- A four-range cached preflight, two of them read-only.
  -- remap_plane consumes a remainder after the unused quotient local.
  -- Substituting the quotient must break the source correspondence.
  let plane ← Vive.Compiler.load "../../core/spec/examples/storage-byte-map-context.vive"
  let mapped ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) plane "remap_plane")
  let swapped := mapped.product.unit.definitions.map (·.replace " = n % d;" " = n / d;")
  let bad := {mapped.product.unit with definitions := swapped}
  if (Native.ViewC.Group.readGroup mapped.graph "remap_plane" mapped.header.wrapper.target bad).isOk then
    throwError "accepted a quotient in place of the required remainder"
  let decimal ← Vive.Compiler.load "../../core/std/ascii.vive"
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request true) decimal "ascii_write_decimal")

  let program ← Vive.Compiler.load "../../core/bench/utf8-mutate/replace.vive"
  discard <| IO.ofExcept (certify (request false) program "replace_history")

  -- Four adjacent result words can share one address check. A
  -- shorter block would miss an overlap at the last result.
  let bundle ← Vive.Compiler.load "../../core/bench/optimizer/result-ranges/publish.vive"
  let grouped ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) bundle "publish")
  let text := grouped.header.text.replace "result_group, UINT64_C(32)" "result_group, UINT64_C(24)"
  let product := {grouped.product with unit := {grouped.product.unit with definitions := [text]}}
  if (Native.ViewC.inspect grouped.original "vive_bytes" false product).isOk then throwError "accepted incomplete result group"

  -- Sign extension uses a width-specific C helper. The complete
  -- worker proof requires its actual declaration in the same unit.
  let math ← Vive.Compiler.load "../../core/bench/optimizer/word-narrow/words.vive"
  -- The local in fields holds a 32-bit mask and the results of
  -- three different packed byte reads, including their short edges.
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) math "fields")
  let signs ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) math "product_call")
  let missing := {signs.product.unit with declarations := []}
  if (Native.ViewC.Group.inspect signs.graph "product_call" signs.header.wrapper.target missing).isOk then
    throwError "accepted missing shift helper"

run_cmd
  -- The output lanes use both the pointer and struct return forms.
  let dir := "../../surface/tests/libraries/"
  let client ← ViveProofs.Supplied.Snapshot.load (dir ++ "scoped-byte-traversal/source.vive") (dir ++ "mutable-bytes/provider.vive")
  let source ← IO.ofExcept client.compile
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request true) source.program "run")
  let e ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) source.program "run")

  -- The range reaches the last byte when the endpoint equals the
  -- parent length. A different comparison rejects that valid call.
  let defs := e.product.unit.definitions.map (·.replace " > " " >= ")
  let altered := {e.product.unit with definitions := defs}
  if (Native.ViewC.Group.inspect e.graph "run" e.header.wrapper.target altered).isOk then throwError "accepted different window check"

  let windows ← Vive.Compiler.load "../../core/bench/byte-inputs/aliases.vive"
  for name in ["walk","aliases","window_at"] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) windows name)

  -- The two checked windows in window_at justify reading their
  -- first bytes unconditionally. An invocation on whole views can
  -- supply an empty argument to the same helper body.
  let whole ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) windows "aliases")
  let defs := whole.product.unit.definitions.map (·.replace "if (!(UINT64_C(0) < a0.len)) goto L9; " "")
  let altered := {whole.product.unit with definitions := defs}
  if (Native.ViewC.Group.inspect whole.graph "aliases" whole.header.wrapper.target altered).isOk then
    throwError "accepted unchecked access through a possibly empty view"

  -- A valid-looking check names the first pointer twice, leaving a
  -- potential alias between the second result and the input bytes.
  let test := "vv_byte_ranges_overlap(p0, n0, result1, sizeof *result1)"
  let alias := test.replace "result1" "result0"
  let product := { e.product with unit := { e.product.unit with definitions := [e.header.text.replace test alias] } }
  if (Native.ViewC.inspect e.original "vive_bytes" false product).isOk then throwError "accepted missing alias check"

  let bytes ← ViveProofs.Supplied.Snapshot.load "../../surface/std/bytes.vive" "../../core/std/byte_order.vive"
  for mode in [false,true] do
    for fast in [false,true] do
      discard <| IO.ofExcept (Services.Edits.certify bytes "fill" (request mode) .fill (some fast))
      discard <| IO.ofExcept (Services.Edits.certify bytes "reverse" (request mode) .reverse (some fast))
      discard <| IO.ofExcept (Services.Comparison.certify bytes "compare" (request mode) .compare (some fast))
      discard <| IO.ofExcept (Services.Comparison.certify bytes "equal" (request mode) .equal (some fast))

  let eq ← IO.ofExcept (Services.Comparison.certify bytes "equal" (request true) .equal (some true))
  let alias := eq.code.product.unit.definitions.map (·.replace "memcmp(a0.data, a1.data," "memcmp(a0.data, a0.data,")
  let self := {eq.code.product.unit with definitions := alias}
  if (Native.ViewC.Group.readGroup eq.code.graph "equal" eq.wrapper.target self).isOk then
    throwError "accepted comparison with the same data in both operands"

  -- The private comparison helper chooses a destination from the
  -- sign of memcmp on the remaining bytes after packed words.
  let cmp ← IO.ofExcept (Services.Comparison.certify bytes "compare" (request true) .compare (some true))
  let reversed := cmp.code.product.unit.definitions.map fun s =>
    (s.replace "end <= a0.len && end <= a1.len" "end <= a1.len && end <= a0.len").replace
      "a0.data+s5, a1.data+s5" "a1.data+s5, a0.data+s5"
  let swapped := {cmp.code.product.unit with definitions := reversed}
  if (Native.ViewC.Group.readGroup cmp.code.graph "compare" cmp.wrapper.target swapped).isOk then
    throwError "accepted reversed operands in the byte comparison tail"

  -- Continue returns to the lexical header of the current row's
  -- traversal. The two loops operate on the same byte allocation.
  let affine ← Vive.Compiler.load "../../core/tests/integration/loop_affine/kernels.vive"
  let loop ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) affine "row_pair" (profile:=some false))
  let early := loop.product.unit.definitions.map (·.replace "continue;" "return true;")
  let exit := {loop.product.unit with definitions := early}
  if (Native.ViewC.Group.readGroup loop.graph "row_pair" loop.header.wrapper.target exit).isOk then
    throwError "accepted a premature return at a loop continuation"

  -- The selected bit goes to the byte allocation and then moves
  -- into the output slot. Changing that bit affects both results.
  let classify ← IO.ofExcept (Vive.Compiler.fromSource "proc classify in dst:mutbytes result?:word ok = result err =
  locals tag:word octet:word
  bytes.load octet dst 0 ?
  lt octet 128 -> low high
low:
  set tag 7
  jump finish
high:
  set tag 135
finish:
  bytes.store dst 0 tag ?
  move tag result
  return ok
end")
  for mode in [false,true] do
    let e ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) classify "classify")
    let masks := e.product.unit.definitions.map (·.replace "& UINT64_C(128)" "& UINT64_C(64)")
    let changed := {e.product.unit with definitions := masks}
    if (Native.ViewC.Group.readGroup e.graph "classify" e.header.wrapper.target changed).isOk then
      throwError "accepted the wrong bit in the byte classification"

  -- The helper copies all but the last lane. The caller observes
  -- the updated cursors and last load even when the scan refuses.
  let scans ← Vive.Compiler.load "../../core/bench/byte-ranges/scan.vive"
  for name in ["observe_up","observe_down"] do
    for speed in [false,true] do
      let checked ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) scans name (profile:=some speed))
      let broken := checked.product.unit.definitions.map fun text =>
        if speed then text.replace "const uint64_t skip = laps - 1;" "const uint64_t skip = laps;"
        else text.replace "memmove(" "memcpy("
      let wrong := {checked.product.unit with definitions := broken}
      if (Native.ViewC.Group.readGroup checked.graph name checked.header.wrapper.target wrong).isOk then
        throwError "accepted a different copy of overlapping bytes"

  -- Versioned fills can use memset after proving the full extent.
  -- An unsuccessful fast-path guard resumes the original stores.
  let fills ← Vive.Compiler.load "../../core/tests/integration/ordered_loops/transfers.vive"
  let cfg := request false
  let fill ← IO.ofExcept (ViveProofs.Renderer.Views.inspect cfg fills "fill" (profile:=some true))
  let wrong := fill.product.unit.definitions.map fun text =>
    (text.replace "if (a3 <= UINT8_MAX) {" "if (UINT64_C(0) <= UINT8_MAX) {").replace "(int)a3, bytes" "(int)UINT64_C(0), bytes"
  let changed := {fill.product.unit with definitions := wrong}
  if (Native.ViewC.Group.readGroup fill.graph "fill" fill.header.wrapper.target changed).isOk then
    throwError "accepted a bulk fill whose byte differs from the ordinary store"

  -- The index and right-hand side of ordered both edit the input.
  -- window passes a mutable child starting inside that allocation.
  let files ← Vive.Source.load (dir ++ "byte-stores/source.vive")
  for name in ["snapshot","index_guard","ordered","window"] do
    for mode in [false,true] do
      discard <| IO.ofExcept (Document.certifyFiles files name (request mode))

  -- The provider changes a byte before returning failure. The
  -- client recovers with an authored error packet.
  let service ← ViveProofs.Supplied.Snapshot.load (dir ++ "mutable-bytes/candidate.vive") (dir ++ "mutable-bytes/provider.vive")
  discard <| IO.ofExcept (Document.certifyClient service "refuse" (request false))

  let raw ← Vive.Compiler.load (dir ++ "mutable-bytes/provider.vive")
  let ops : List (String × Reference.Library.Bytes.Access.Operation) := [
    ("byte_length",.length),("load_byte",.load),("store_byte",.store),("write_then_refuse",.writeThenRefuse)]
  for (name,op) in ops do
    for mode in [false,true] do
      let a ← IO.ofExcept <| ViveProofs.Renderer.Views.inspect (request mode) raw name
      unless (Access.service? a op).isSome do throwError "unproved provider effect for {name}"

  -- This worker edits a byte before refusing. Changing the selected
  -- address or publishing the error code as success changes its effect.
  let name := "write_then_refuse"
  let a ← IO.ofExcept <| ViveProofs.Renderer.Views.inspect (request false) raw name
  for (before,after) in [("a0.data[a1]","a0.data[a2]"),("return false;","return true;")] do
    let u := { a.product.unit with definitions := [a.image.definition.text.replace before after] }
    if (Native.ViewC.inspectUnit a.graph name a.header.wrapper.target u).isOk then throwError "accepted altered byte worker"

  -- Named fields commit the kind byte before the count can refuse.
  -- The native copy and portable stores must encode the same order.
  let named ← Vive.Compiler.load "../../core/spec/examples/named-byte-fields.vive"
  let packet ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) named "header_write")
  let defs := packet.product.unit.definitions.map (·.replace "VV_BIG_WORD" "VV_LITTLE_WORD")
  let altered := {packet.product.unit with definitions := defs}
  if (Native.ViewC.Group.inspect packet.graph "header_write" packet.header.wrapper.target altered).isOk then
    throwError "accepted host-dependent field order"

  let pairs ← Vive.Compiler.load "../../core/spec/examples/storage-u48.vive"
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request true) pairs "swap_field")

  -- The helper returns only bits 12..19 to the first caller. The
  -- other caller has an exit that exposes the entire decoded word.
  let masks ← Vive.Compiler.load "../../core/tests/integration/checked_optimizer/accesses.vive"
  for name in ["header_through_calls","header_full_exit","join_tags"] do
    let (reachable,_) ← IO.ofExcept (masks.reachableNamed name)
    let prepared ← IO.ofExcept ((request false).prepare reachable name)
    unless (ViveProofs.Optimization.BitDemand.inspect? prepared.lowering name).isSome do
      throwError "unproved physical reads for {name}"
    if name == "header_full_exit" then
      let cut : BitDemand.Flow.Reads := fun _ _ l => (BitDemand.window? l 0xff000).getD (.full l)
      if (BitDemand.Flow.audit prepared.lowering.graph name cut).isSome then
        throwError "accepted a shortened field whose full value is returned"

  -- This displacement and its matching shift select a valid big-endian
  -- field inside the logical read. They lose the low four required bits.
  let cut ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request true) masks "header_through_calls")
  let defs := cut.product.unit.definitions.map fun text =>
    (text.replace "+ 5" "+ 4").replace "(value << 8)" "(value << 16)"
  let wrong := {cut.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup cut.graph "header_through_calls" cut.header.wrapper.target wrong).isOk then
    throwError "accepted an incorrect field across a helper call"

  -- The helper reads a caller's automatic word through its address.
  -- The first two clients need only a field of the underlying load.
  for name in ["borrowed_call","borrowed_header","borrowed_copy"] do
    let (selected,_) ← IO.ofExcept (masks.reachableNamed name)
    for mode in [false,true] do
      discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request mode) selected name masks)

  let name := "borrowed_call"
  let (selected,_) ← IO.ofExcept (masks.reachableNamed name)
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) selected name masks)
  let u := a.product.unit
  let width := u.declarations.map (·.replace "const uint64_t *vv_ref_" "const uint32_t *vv_ref_")
  let conflict := u.definitions.map (·.replace "s6, &s5" "s6, &s4")
  for changed in [{u with declarations := width},{u with definitions := conflict}] do
    if (Native.ViewC.Group.readGroup a.graph name a.header.wrapper.target changed).isOk then
      throwError "accepted an invalid pointer to a captured word"

open Vive.C.Views (Descriptor) in
run_cmd
  let root := "measure_raw"
  let input ← Vive.Compiler.load "../../core/bench/utf8-owned-bytes/raw.vive"
  let (p,_) ← IO.ofExcept (input.prepareRoots root)
  let req := request false
  let prod := (← IO.ofExcept (Authority.inspect req input p root)).product
  let lower := (← IO.ofExcept (req.prepare p root)).lowering
  let read := fun raw => Vive.Compiler.Rendered.Views.Providers.read req p lower.graph root (.ok raw) (Vive.Compiler.Optimization.choices lower)
  let _ ← IO.ofExcept (read prod)
  let defs := prod.unit.definitions.map (·.replace "text_meter(" "other_meter(")
  if (read {prod with unit := {prod.unit with definitions := defs}}).isOk then throwError "accepted a substituted text provider"
  let src : Descriptor := ⟨some ⟨0,0⟩,1⟩
  let h : ABI.Caller := ⟨fun i => 16 + i.toUInt64 * 16,[.view src],fun _ => some ⟨1,0⟩,false⟩
  let m := #[ByteArray.mk #[0xff],ByteArray.mk (Array.replicate 8 5)]
  let host : Vive.C.Scalar.Foreign.Service (List UInt64) := fun _ args sent =>
    (⟨sent.isEmpty,#[]⟩,sent ++ [(args[1]?).join.getD 9])
  let (.returned (.flag false) out,[0,2]) := ViveProofs.Renderer.Views.Providers.run .words prod host h m [] 500
    | throwError "different UTF-8 meter result or service history"
  unless out[1]!.data == m[1]!.data do throwError "refusing meter published a result"

open Vive.C.Views (Descriptor) in
run_cmd
  -- The service edits the borrowed byte before refusing. The caller
  -- handles that refusal by loading the updated byte as its result.
  let name := "observed"
  let input ← Vive.Compiler.load "../../core/bench/foreign/writable-view/writes.vive"
  let (p,_) ← IO.ofExcept (input.prepareRoots name)
  let req := request false
  let prod := (← IO.ofExcept (Authority.inspect req input p name)).product
  let lower := (← IO.ofExcept (req.prepare p name)).lowering
  let read := fun raw => Vive.Compiler.Rendered.Views.Providers.read req p lower.graph name (.ok raw)
    (Vive.Compiler.Optimization.choices lower) .borrowed
  let _ ← IO.ofExcept (read prod)
  let decls := prod.unit.declarations.map (·.replace "ff_fill(uint8_t *" "ff_fill(const uint8_t *")
  if (read {prod with unit := {prod.unit with declarations := decls}}).isOk then
    throwError "accepted an immutable prototype for a mutable provider"
  let src : Descriptor := ⟨some ⟨0,0⟩,1⟩
  let h : ABI.Caller := ⟨fun i => 16 + i.toUInt64 * 16,[.view src,.word 3],fun _ => some ⟨1,0⟩,false⟩
  let expected := ByteArray.mk #[17]
  let m := #[ByteArray.mk #[5],ByteArray.mk (Array.replicate 8 0)]
  let host : Vive.C.Views.Foreign.Service Bool := fun sym sent _ =>
    (⟨⟨false,#[]⟩,sent.heap.set! 0 expected⟩,sym == "ff_fill" && sent.args == #[some (.view src),some (.word 3),none])
  let (.returned (.flag true) out,true) := ViveProofs.Renderer.Views.Providers.run .borrowed prod host h m false 20
    | throwError "lost the foreign refusal or its borrowed arguments"
  unless out[0]!.data == expected.data && out[1]!.data == #[17,0,0,0,0,0,0,0] do
    throwError "missed a host edit visible on refusal"

run_cmd
  let name := "reported"
  let input ← Vive.Compiler.load "../../core/bench/foreign/readonly-view/views.vive"
  let (p,_) ← IO.ofExcept (input.prepareRoots name)
  let req := request false
  let prod := (← IO.ofExcept (Authority.inspect req input p name)).product
  let lower := (← IO.ofExcept (req.prepare p name)).lowering
  let read := fun raw => Vive.Compiler.Rendered.Views.Providers.read req p lower.graph name (.ok raw)
    (Vive.Compiler.Optimization.choices lower) .borrowed
  discard <| IO.ofExcept (read prod)
  let reversed := prod.unit.definitions.map fun defn =>
    if (defn.splitOn "ff_split_report(").length > 1 then defn.replace "if (!" "if (" else defn
  if (read {prod with unit := {prod.unit with definitions := reversed}}).isOk then
    throwError "accepted a provider that published the other exit's result"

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
  let sub := unit.definitions.map (·.replace " + vv_ieee_f32(" " - vv_ieee_f32(")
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
    let wrong := active.unit.definitions.map (·.replace "[e20] =" "[e11] =")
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
private ambient dot f64.region_expr x0 + x1*x2 - x3
private fn shifted src:bytes start stop, bias:f64 -> out
  let acc x y next:f64
  fp.from_bits acc 0
  for i in start..stop
    a = src.u64be[8 * i]?
    b = src.u64le[(i - start) * 8]?
    fp.from_bits x a
    fp.from_bits y b
    invoke dot acc x y bias next ?
    acc = next
    drop next
  fp.bits out acc
fn exercise src:bytes start stop raw -> out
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
      let .ordered bound := e.binding | throwError "missing ordered postlude"
      let some q := p.findProc? name | throwError "missing source root"
      let some _ := Native.ViewC.Region.Ordered.validate bound.kernel bound.final p q | throwError "wrong source postlude"
      let reorder := defs.map (·.replace "vectorize(disable)" "vectorize(enable)")
      if (read reorder).isOk then throwError "accepted a directive enabling loop vectorization"
      let later := defs.map (·.replace "p1)[UINT64_C(0)] =" "p1)[UINT64_C(1)] =")
      if (read later).isOk then throwError "accepted a postlude updating the second row"

