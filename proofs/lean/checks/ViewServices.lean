-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import Vive.Compiler.Coverage.RenderedObjects
import Vive.C.RuntimeHeader
import ViveProofs.Renderer.Views
import ViveProofs.Optimization.BitDemand

/-! Certify byte libraries and foreign providers through the public C ABI. -/

open ViveProofs.Renderer.Views Vive.Compiler.Rendered Vive.Core

private def request (value : Bool) : Request :=
  {symbol := "vive_bytes", options := {valueRoots := if value then ["vive_bytes"] else []}}

private def checkWindow (file name : String) (changes : List (String × String)) : Lean.Elab.Command.CommandElabM Unit := do
  let p ← Vive.Compiler.load (System.FilePath.mk "../../core/tests/integration" / file)
  let (g,_) ← IO.ofExcept (p.prepareRoots name)
  let l ← IO.ofExcept (Vive.Compiler.Coverage.products p g name).lowering.get
  let u ← IO.ofExcept l.render
  let read := fun unit => do
    let f ← Native.ObjectC.Group.readLayout l.graph (Vive.C.Objects.Machine.Index.prepare unit) (name,l.toModule.symbol name)
    let some pc := f.proc.code.findIdx? (Native.ObjectC.Group.typedWindow f.proc) | throw "missing typed window"
    return (Native.ObjectC.Group.readWindowCall f l.toModule.symbol pc).isSome
  unless (← IO.ofExcept (read u)) do throwError "missing typed window proof for {name}"
  for (before,after) in changes do
    let definitions := u.definitions.map (·.replace before after)
    if (read {u with definitions}).toOption == some true then throwError "accepted changed window at {before}"

run_cmd
  checkWindow "object_providers/provider.vive" "revise" [("* 32 :", "* 8 :"), (".len - a1", ".len")]
  checkWindow "packages/queue/lib.vive" "forward_rows" [("* 8 :", "* 1 :"), ("const vv_mutbytes *a1", "const vv_bytes *a1")]

run_cmd
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  for wide in [false,true] do
    unless Loans.Rows.run wide header 7 5 2 (-2) 3 == some true do
      throwError "could not link the descending row test"
  if (Loans.Rows.helper (header.replace "rows - 1, back" "rows - 2, back")).isSome then
    throwError "accepted a footprint that omits the final row"
  -- An out-of-range final row refuses even a member that fits by itself.
  let p ← IO.ofExcept (Vive.Compiler.fromSource "pub fn mark(edit data:mutbytes, origin width pitch rows index:word)
  let row:mutbytes
  bytes.window row data origin width pitch rows index ?
  if width != 0
    reverse := pitch.msb != 0
    row[0] = if reverse then 42 else 17
")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) p "mark")
  let heap := #[ByteArray.mk (Array.replicate 7 0)]
  for (origin,pitch,rows,ok,byte) in [(5,-2,3,true,42),(5,-2,4,false,0),(1,0,3,true,17)] do
    let input : ABI.Caller := ⟨fun _ => 16,
      [.view ⟨some ⟨0,0⟩,7⟩,.word origin,.word 2,.word pitch,.word rows,.word 2],fun _ => none,false⟩
    let .returned (.flag status) out := ABI.call a.product.unit.definitions a.header.wrapper .specified 30 input heap
      | throwError "stuck selecting a guarded row"
    unless status == ok && out[0]!.data == #[0,byte,0,0,0,0,0] do
      throwError "wrong status or byte for pitch {pitch}"
  for (before,after_) in [(" * "," + "),("bool s","uint64_t s")] do
    let defs := a.product.unit.definitions.map (·.replace before after_)
    if (Native.ViewC.Group.readGroup a.graph "mark" a.header.wrapper.target
        {a.product.unit with definitions := defs}).isOk then
      throwError "accepted an inconsistent row offset or Boolean local"

run_cmd
  let p ← Vive.Compiler.load "../../core/std/byte_difference.vive"
  let name := "byte_difference_bounds"
  for speed in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) p name (profile := some speed))
    let defs := a.product.unit.definitions.map fun text =>
      if speed then text.replace " & UINT64_C(255)" " & UINT64_C(127)"
      else text.replace " = false;" " = true;"
    if (Native.ViewC.Group.readGroup a.graph name a.header.wrapper.target
        {a.product.unit with definitions := defs}).isOk then
      throwError "accepted a changed fill mask or comparison mode"

run_cmd
  -- The fallback backedge repeats the checked body. Entering
  -- the bounded copy here would bypass the two extent checks.
  let swap ← Vive.Compiler.load "../../core/bench/byte-windows/split-at.vive"
  let exchange ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) swap "swap_after" (profile := some true))
  let edges := exchange.image.all.findSome? fun f => f.worker.blocks.findSome? fun (_,op) =>
    match op with | .preheader b => some b.edges | _ => none
  let some e := edges | throwError "missing exchange dispatch"
  let jump := fun dst => ": goto " ++ dst ++ ";"
  let defs := exchange.product.unit.definitions.map (·.replace (jump e.no) (jump e.yes))
  let bypass := {exchange.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup exchange.graph "swap_after" exchange.header.wrapper.target bypass).isOk then
    throwError "accepted an unguarded entry to a bounded copy"

  -- Four calls share a helper whose shifted 32-bit locals are
  -- justified by the field widths supplied by every caller.
  let base64 ← Vive.Compiler.load "../../core/std/base64.vive"
  discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) base64 "base64_encode_four")

  -- The first load overwrites its index. The second load must
  -- check the byte it just read even when the loop limit fits.
  let loops ← Vive.Compiler.load "../../core/bench/optimizer/byte-loops/loops.vive"
  let chase ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) loops "chase_range")
  let defs := chase.product.unit.definitions.map (·.replace "L4: if (!((*a1) < a0.len))" "L4: if (!(a2 < a0.len))")
  let altered := {chase.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup chase.graph "chase_range" chase.header.wrapper.target altered).isOk then
    throwError "accepted the loop limit as a bound on a loaded index"

  -- The inner copy needs the source extent on every entry and
  -- must use the same limit in its literal and ordinary tests.
  let maps ← IO.ofExcept (Vive.Compiler.fromSource "pub fn copy(src:bytes, edit dst:mutbytes, n:word)
  for _ in ..3
    for i in ..n
      dst[dst.len -% (i +% 1)] = src[i]
")
  let name := "copy"
  for speed in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) maps name (profile := some speed))
    for (test_,wrong) in [("a2 <= a0.len", "a2 <= a1.len"), ("a2 == UINT64_C(2) ?", "a2 == UINT64_C(3) ?")] do
      let defs := a.product.unit.definitions.map (·.replace test_ wrong)
      if (Native.ViewC.Group.readGroup a.graph name a.header.wrapper.target {a.product.unit with definitions := defs}).isOk then
        throwError "accepted the wrong bound {wrong}"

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
  let decimal ← Vive.Compiler.load "../../core/std/ascii_digits.vive"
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
  if (Native.ViewC.Group.readGroup signs.graph "product_call" signs.header.wrapper.target missing).isOk then
    throwError "accepted missing shift helper"

run_cmd
  -- Returning on the inner backedge would skip the rest of both
  -- traversals over the same byte allocation.
  let affine ← Vive.Compiler.load "../../core/tests/integration/loop_affine/kernels.vive"
  let loop ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) affine "row_pair" (profile:=some false))
  let early := loop.product.unit.definitions.map (·.replace "L9: goto L3;" "L9: return true;")
  let exit := {loop.product.unit with definitions := early}
  if (Native.ViewC.Group.readGroup loop.graph "row_pair" loop.header.wrapper.target exit).isOk then
    throwError "accepted a premature return at a loop continuation"

  -- The selected bit goes to the byte allocation and then moves
  -- into the output slot. Changing that bit affects both results.
  let classify ← IO.ofExcept (Vive.Compiler.fromSource "pub proc classify in dst:mutbytes result?:word ok = result err =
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
  let path := "../../core/bench/byte-ranges/scan.vive"
  let scans ← Vive.Compiler.load path
  for name in ["observe_up","observe_down"] do
    for speed in [false,true] do
      let checked ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) scans name (profile:=some speed))
      let changes := if speed then [("const uint64_t skip = laps - 1;", "const uint64_t skip = laps;")]
        else [("memmove(", "memcpy("), (".len - ", ".len + ")]
      for (pattern,invalid) in changes do
        let broken := checked.product.unit.definitions.map (·.replace pattern invalid)
        let wrong := {checked.product.unit with definitions := broken}
        if (Native.ViewC.Group.readGroup checked.graph name checked.header.wrapper.target wrong).isOk then
          throwError "accepted a different copy or extent for overlapping bytes"

  -- The true edge can lead back into the loop.
  let source ← IO.FS.readFile path
  let swapped ← IO.ofExcept (Vive.Compiler.fromSource (source.replace
    "eq 0 left -> done body" "le 1 left -> body done"))
  for speed in [false,true] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) swapped "observe_down" (profile:=some speed))

  -- Versioned fills can use memset after proving the full extent.
  -- An unsuccessful fast-path guard resumes the original stores.
  let fills ← Vive.Compiler.load "../../core/tests/integration/ordered_loops/transfers.vive"
  let cfg := request false
  for speed in [false,true] do
    let fill ← IO.ofExcept (ViveProofs.Renderer.Views.inspect cfg fills "fill" (profile:=some speed))
    let wrong := fill.product.unit.definitions.map fun text =>
      (text.replace "if (a3 <= UINT8_MAX) {" "if (UINT64_C(0) <= UINT8_MAX) {").replace "(int)a3, bytes" "(int)UINT64_C(0), bytes"
    let changed := {fill.product.unit with definitions := wrong}
    if (Native.ViewC.Group.readGroup fill.graph "fill" fill.header.wrapper.target changed).isOk then
      throwError "accepted a bulk fill whose byte differs from the ordinary store"

  -- The range binding in the unary writer jumps to the store.
  -- Clearing its middle bytes must preserve both partial bytes.
  let source ← IO.FS.readFile "../../core/std/bit_writer.vive"
  let bits ← IO.ofExcept (Vive.Compiler.fromSource (source ++ "
pub fn mark dst start count
  pos := start
  bits_write_unary(dst,edit pos,count)?
"))
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect cfg bits "mark" (profile:=some true))
  let h : ABI.Caller := ⟨fun _ => 16,[.view ⟨some ⟨0,0⟩,12⟩,.word 3,.word 87],fun _ => none,false⟩
  let heap := #[ByteArray.mk (Array.replicate 12 0xff)]
  let .returned (.flag true) out := ABI.call a.product.unit.definitions a.header.wrapper .specified 200 h heap
    | throwError "refused a unary write across ten whole bytes"
  unless out[0]!.data == #[0xe0] ++ Array.replicate 10 0 ++ #[0x3f] do throwError "wrong unary fill"

  let dir := "../../surface/tests/libraries/"
  -- Replay the archived physical declarations with explicit export visibility.
  let retained ← IO.FS.readFile (dir ++ "mutable-bytes/provider.vive")
  let raw ← IO.ofExcept (Vive.Compiler.fromSource (retained.replace "\nproc " "\npub proc "))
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
    let definitions := a.product.unit.definitions.map (·.replace before after)
    let u := {a.product.unit with definitions}
    if (Native.ViewC.Group.readGroup a.graph name a.header.wrapper.target u).isOk then throwError "accepted altered byte worker"

  -- Named fields commit the kind byte before the count can refuse.
  -- The native copy and portable stores must encode the same order.
  let named ← Vive.Compiler.load "../../core/spec/examples/named-byte-fields.vive"
  let packet ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request false) named "header_write")
  let defs := packet.product.unit.definitions.map (·.replace "VV_BIG_WORD" "VV_LITTLE_WORD")
  let altered := {packet.product.unit with definitions := defs}
  if (Native.ViewC.Group.readGroup packet.graph "header_write" packet.header.wrapper.target altered).isOk then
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
  for value in [false,true] do
    let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request value) selected name masks)
    let u := a.product.unit
    let width := u.declarations.map (·.replace "typedef const uint64_t *" "typedef const uint32_t *")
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
  for fast in [false,true] do
    let prod ← IO.ofExcept (Vive.Compiler.Rendered.Views.Profile.output (some fast) (.ok prod))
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
  -- A returned code of zero must still distinguish refusal from a bad pointer.
  let p ← IO.ofExcept (Vive.Compiler.fromSource "pub proc sample in dst:mutbytes first?:word code?:word ok = first code err = code
  set code 0
  bytes.store dst 0 19 ?
  set first 7
  return ok
end")
  let a ← IO.ofExcept (ViveProofs.Renderer.Views.inspect (request true) p "sample")
  let w := a.header.wrapper
  unless ABI.refusalReply w [7,0] == .refused [0,0] && ABI.decline w == .record false [0,0] do
    throwError "lost the refusal marker or published an uninitialized result"
  for changed in [".refused = true", ".refused = true, .out_first = x1", ".refused = true, .out_code = x1"] do
    let text := a.header.text.replace ".refused = true, .out_code = x2" changed
    let product := {a.product with unit := {a.product.unit with definitions := [text]}}
    if (Native.ViewC.inspect a.original "vive_bytes" true product).isOk then
      throwError "accepted a different refusal slot"
