-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import Vive.C.RuntimeHeader
import ViveProofs.ABI.Resources.Threaded.Public
import Vive.C.Compaction.Header.Reader
import Vive.C.Objects.Arrays.Helper
import Vive.Compiler.Rendered.Compaction.Drain.Ordered
import Vive.C.Exchange.Locator
import Vive.Compiler.Optimization.Filling
import Vive.Compiler.Rendered.ObjectStorage
import ViveProofs.Renderer.BufferEnd.Read
import ViveProofs.ABI.Resources.Aligned.Public
import ViveProofs.ABI.Resources.Sites.Public

open Vive Core
open ViveProofs.ABI.Resources

run_cmd
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  unless C.Exchange.sparseHas header do throwError "unrecognized sparse membership helper"
  unless (C.Compaction.Header.inspect? header).isSome do throwError "unrecognized cursor measure or slice opening"
  unless C.Objects.Arrays.Helper.checked header do throwError "unrecognized object slice helper"
  for wrong in [header.replace "start * stride : NULL" "count * stride : NULL",
                header.replace "} vv_slice;" "} other;"] do
    if (C.Compaction.Header.inspect? wrong).isSome || C.Objects.Arrays.Helper.checked wrong then
      throwError "accepted a mismatched slice offset or descriptor"
  unless C.Resources.Runs.checked header do throwError "unrecognized slot occupancy helpers"
  if C.Resources.Runs.checked (header.replace "memcpy(&r.hi, p+1+(2*i+1)" "memcpy(&r.hi, p+1+(2*i)") then
    throwError "accepted a compressed run with the wrong right endpoint"
  let files ← Source.load "../../core/bench/deque-contiguous/occupied.vive"
  let _ ← IO.ofExcept (Runs.verifyFiles files "occupied_case" (.slots .owner))
  let host ← IO.FS.readFile "../../core/runtime/host_owned_storage.h"
  unless (C.Resources.Aligned.inspect? host).isSome do throwError "unrecognized aligned allocator helpers"
  if (C.Resources.Aligned.inspect? (host.replace "VV_FREE(base);" "VV_FREE(data);")).isSome then
    throwError "accepted release of the adjusted payload pointer"
  let files ← Source.load "../../core/tests/integration/objects/packets.vive"
  let profile := C.Resources.Aligned.Profile.mk .slots "vv_obj_Packet"
  let ty := Ty.slots (.named "Packet" [])
  let f ← IO.ofExcept (Aligned.verify profile files "reserve" ty)
  let ds := f.product.unit.declarations.map (·.replace "_Alignof(vv_obj_Packet)" "_Alignof(vv_slots)")
  if (Vive.Compiler.Rendered.Resources.aligned profile (C.Resources.read ds) f.entry.lowering ty).isSome then
    throwError "accepted an inconsistent element alignment argument"
  unless (C.Resources.Header.inspect? header).isSome do throwError "unrecognized storage helpers"
  if (C.Resources.Header.inspect? (header.replace "VV_FREE(buf->data);" "VV_FREE(NULL);")).isSome then
    throwError "accepted a free helper that lost the original pointer"
  let mapFile := "bench/hash-storage/first_map_owners.vive"
  let map ← Compiler.load ("../../core/" ++ mapFile)
  let [select] := map.procs.filter (·.decl.sourceName == "map_entry") | throwError "missing map_entry"
  let some (Ty.named lookup _) := (select.decl.args.find? (·.name == "result")).map (·.ty)
    | throwError "missing map entry result"
  for (path,root,ty,old,changed) in [
      ("tests/integration/place_values/values.vive","staged",Ty.named "Pair" [],"p->f1","p->f0"),
      ("tests/integration/objects/packets.vive","sample",Ty.named "Packet" [],"#ifndef VV_OBJECT_","#ifdef OTHER_"),
      ("tests/integration/objects/packets.vive","sample",Ty.named "Packet" [],"static_assert(alignof(","static_assert(sizeof("),
      ("tests/integration/objects/packets.vive","owners",Ty.array 2 .owner,"i = 2; i--","i = 1; i--"),
      (mapFile,"first_owned_map",Ty.named lookup [.owner,.owner],"case 0:","case 1:"),
      ("bench/borrow-results/project.vive","projections",Ty.buf .owner,"--p->len","p->len--"),
      ("bench/storage-growth/grow.vive","grow",Ty.slots .owner,"p->used[i]","p->used[0]"),
      ("bench/compact-finish/finish_owners.vive","finish_owners_run",Ty.compact .owner,"i-- > p->read","i-- > 0")] do
    let files ← Source.load ("../../core/" ++ path)
    let f ← IO.ofExcept (verifyFiles files root ty)
    let parts := f.product.unit.declarations
    let wrong := C.Resources.read (parts.map (·.replace old changed))
    if (Compiler.Rendered.Resources.inspect wrong f.entry.lowering ty).isOk then
      throwError "accepted an incorrect member traversal"
  let badStore := [(" - index;"," + index;"),("->data = base","->data = up"),
                   ("\n  resume = 0;","\n  resume = 1;")]
  let badCell := [("data == NULL","data != NULL"),("_Alignof(void *) - (uintptr_t)1","_Alignof(void *) + (uintptr_t)1"),
                  ("link[9 > _Alignof(void *)]","link[0]"),("case 1: phase","case 0: phase")]
  for (file,root,ty,edits) in [
      ("tests/integration/place_values/values.vive","release_chain",Ty.slots (.named "Chain" []),badStore),
      ("bench/owned-vector/recursive.vive","dispose_forest",Ty.slots (.named "Forest" []),badStore),
      ("bench/owned-vector/recursive.vive","detach",Ty.slots (.named "Node" [.owner]),badStore),
      ("tests/integration/objects/nested_drop.vive","nested",Ty.cell (.named "Tree" []),
        [(".tag == 1",".tag == 0"),("data == NULL","data != NULL"),("f0.f0","f0.f1")]),
      ("tests/integration/objects/storage.vive","fan",Ty.cell (.named "Fan" []),badCell)] do
    let files ← Source.load ("../../core/" ++ file)
    let f ← IO.ofExcept (Threaded.verifyFiles files root ty)
    let before := f.product.unit.declarations
    for (old,next) in edits do
      let wrong := C.Resources.read (before.map fun (t : String) => t.replace old next)
      let linked := Compiler.Rendered.Resources.threaded wrong f.entry.lowering
      if (Compiler.Rendered.Resources.inspectWith linked ty).isOk then
        throwError "accepted an invalid continuation or backing pointer"

run_cmd
  let sig := "bool worker(vv_owner *item)"
  let text := String.intercalate "\n" [sig ++ " {", "goto outer;",
    "outer: ; for (;;) { goto inner;", "inner: ; for (;;) { goto release;",
    "release: vv_owner_drop(&(*item)); goto done;", "}", "}", "done: return true;", "}"]
  let read (src : String) := C.WorkerSource.readAt C.Resources.Sites.parse [src] {} sig "release"
  let some call := read text | throwError "missing release inside fixed loops"
  unless call.symbol == "vv_owner_drop" && call.next == "done" &&
      decide (call.place = .deref (.name "item")) do throwError "altered inner release"
  for bad in [text.replace "goto inner;" "vv_owner *item; goto inner;",
              text.replace "goto release;" "goto next; next: ; vv_owner *item; goto release;",
              text.replace "for (;;)" "if (item)",
              text.replace "done: return" "release: vv_owner_drop(&(*item)); goto done; done: return"] do
    if (read bad).isSome then throwError "accepted a shadowed or ambiguous release"

run_cmd
  let files ← Source.load "../../core/bench/scalar-inputs/borrowed.vive"
  let f ← IO.ofExcept (Sites.verifyFiles files "capacity_write")
  let unit := f.product.unit
  let l := f.entry.lowering
  for (before,after_) in [("vv_drop_1(","vv_drop_2("),("goto L3;","goto L2;")] do
    let ds := unit.definitions.map (·.replace before after_)
    if (Compiler.Rendered.Releases.validate l { unit with definitions := ds }).isOk then
      throwError "accepted an altered destructor call or successor"
  -- The final profile alone selects an altered callee.
  let branch := "#if !VIVE_OBSERVE && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__) && defined(VV_BIG_WORD)"
  let change (line : String) :=
    let other := line.replace "vv_drop_1(" "vv_drop_2("
    if line != other then
      String.intercalate "\n" [branch,other,"#else",line,"#endif"]
    else line
  let ds := unit.definitions.map fun raw => String.intercalate "\n" ((raw.splitOn "\n").map change)
  let .error why := Compiler.Rendered.Releases.validate l { unit with definitions := ds }
      | throwError "missed a conditional destructor change"
  unless why.reason.startsWith "ordinary/speed/swap:" do throwError "{why.reason}"

run_cmd
  let text := "typedef struct { uint8_t tag; union { struct { uint64_t f0; }; struct { uint64_t f1; uint64_t f2; }; }; } vv_choice;" ++
    "typedef struct { vv_choice member; } vv_parent;"
  let some ts := C.Scalar.Lexer.tokenize text | throwError "invalid union fixture"
  let (types,[]) := C.Storage.Parser.group ts.length [] ts | throwError "unread union fixture"
  let some obj := C.Storage.Value.zero types "vv_parent" | throwError "missing nested initializer"
  let some arm := obj.field types "member" | throwError "missing union"
  let read := fun key => (arm.field types key).bind C.Storage.Value.asNat
  unless read "f0" == some 0 && (read "f2").isNone do throwError "wrong initialized union members"

run_cmd
  let source ← Compiler.load "../../core/spec/examples/recursive-stored-record.vive"
  let (src,_) ← IO.ofExcept (source.prepareRoots "main")
  let scope := embeddedPrefix "vive_node"
  let l ← IO.ofExcept (Native.Lowering.prepare src "main" scope true)
  let v ← IO.ofExcept (Compiler.Rendered.ObjectStorage.verifyWorker src l "main" [])
  let u := v.compiled.unit
  -- Classification can ignore the scope. A call still needs the exact callee.
  let definitions := u.definitions.map (·.replace (scope ++ "drop_") "drop_")
  if (Compiler.Rendered.ObjectStorage.inspect src "main" {u with definitions} (l.toModule.symbol "main") []).isOk then
    throwError "linked a recursive finalizer from a different export"

run_cmd
  let source ← Compiler.load "../../core/tests/integration/tooling/vector.vive"
  let root := "filled_pair"
  let (src,_) ← IO.ofExcept (source.prepareRoots root)
  let l ← IO.ofExcept (Native.Lowering.prepare src root "vv_" true)
  let v ← IO.ofExcept (Compiler.Rendered.ObjectStorage.verifyWorker src l root [])
  let u := v.compiled.unit
  -- Both speed branches still return 42 when every request succeeds.
  for count in ([4,5] : List Nat) do
    let definitions := u.definitions.map fun text =>
      let changed := text.replace "vv_buffer_zeroed(&(*a0), a1," s!"vv_buffer_zeroed(&(*a0), UINT64_C({count}),"
      if changed == text then text else
        String.intercalate "\n" ["#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)",changed,"#else",text,"#endif"]
    let verified := Compiler.Rendered.ObjectStorage.inspect src root {u with definitions} (l.toModule.symbol root) []
    if verified.isOk != (count == 4) then
      throwError "wrong allocation decision for {count} elements in the speed profile"

run_cmd
  let source ← Compiler.load "../../surface/spec/examples/reserved-fill.vive"
  let (src,_) ← IO.ofExcept (source.prepareRoots "main")
  let l ← IO.ofExcept (Native.Lowering.prepare src "main" "vv_" true)
  let survey := Compiler.Optimization.Filling.survey
  let .ok v := survey.verify l "main" | throwError "missing typed fill"
  let .ok _ := Compiler.Rendered.ObjectStorage.inspect src "main" v.product.unit (l.toModule.symbol "main") []
    | throwError "missing managed fill worker"
  for (before,after) in [("count = end - start","count = end"),(".len = end;",".cap = end;"),
      ("dst[skip + k] =","dst[k] ="),("(width-skip-1)/16*16","(width-skip-1)/16*8"),
      ("count-k : 2048","count-k : 2049"),("*dst++ =","*dst =")] do
    let ds := v.product.unit.definitions.map (·.replace before after)
    if (survey.validate l {v.product.unit with definitions := ds}).isOk then
      throwError "accepted a fill with {after}"

run_cmd
  let code := "record Pair repr C left right:word derive copy forget\n" ++
    "pub fn filled(edit rows:buffer<Pair>, n:word, seed:Pair)\n  buffer.fill rows 0 n seed ?\n"
  let .ok source := Compiler.fromSource code | throwError "no pair procedure"
  let (src,_) ← IO.ofExcept (source.prepareRoots "filled")
  let l ← IO.ofExcept (Native.Lowering.prepare src "filled" "vv_" true)
  let survey := Compiler.Optimization.Filling.survey
  let .ok v := survey.verify l "filled" | throwError "missing pair fill"
  let unit := v.product.unit
  let reversed := unit.definitions.map fun t =>
    (t.replace ".field_left," ".field_right,").replace ".field_right};" ".field_left};"
  let shifted := unit.definitions.map (·.replace "dst+k, dst," "dst+k, dst+1,")
  let empty := unit.definitions.map (·.replace "if (n > 1024) n = 1024;" "if (n > 0) n = 0;")
  for ds in [reversed,shifted,empty] do
    if (survey.validate l {unit with definitions := ds}).isOk then
      throwError "accepted a changed seed or an invalid prefix copy"

run_cmd
  let source ← Compiler.load "../../core/tests/integration/objects/packets.vive"
  let root := "exchange_key"
  let (src,_) ← IO.ofExcept (source.prepareRoots root)
  let req : Compiler.Rendered.Request := {symbol := "vive_exchange_key"}
  let l := (← IO.ofExcept (req.prepare src root)).lowering
  let .ok v := Compiler.Optimization.Exchange.verify l root | throwError "missing product exchange"
  let unit := v.product.unit
  let short := {unit with definitions := unit.definitions.map (·.replace "sizeof(item)" "1")}
  if (Compiler.Optimization.Exchange.validate l short).isOk then throwError "accepted a partial product exchange"
  for f in l.workerFrames do
    for (instruction,pc) in f.proc.code.toList.zipIdx do
      if (ViveProofs.Renderer.BufferEnd.request instruction).isSome then
        if (ViveProofs.Renderer.BufferEnd.inspect v.product f {} pc).isNone then throwError "missing product insertion"
        if (ViveProofs.Renderer.BufferEnd.packet short (l.emitter f) {} pc).isSome then
          throwError "accepted a partial product insertion"

run_cmd
  let source ← Compiler.load "../../core/examples/collect_once.vive"
  let (src,_) ← IO.ofExcept (source.prepareRoots "demo")
  let l ← IO.ofExcept (Native.Lowering.prepare src "demo" "vv_" true)
  let .ok v := Compiler.Optimization.Exchange.verify l "demo" | throwError "missing nested object exchange"
  let unit := v.product.unit
  let wrong := unit.definitions.map (·.replace ".field_shard;" ".field_generation;")
  if (Compiler.Optimization.Exchange.validate l {unit with definitions := wrong}).isOk then
    throwError "exchanged another word of the same width"

run_cmd
  let code := "record Key repr C a b:u16 derive copy forget\n" ++
    "record Other repr C a b:u16 derive copy forget\n" ++
    "pub fn swap(edit keys:Key[2], val key:Key, other:Other):u16\n" ++
    "  array.exchange keys 0 key ?\n  return other.a + key.a\n"
  let .ok source := Compiler.fromSource code | throwError "missing key procedure"
  let (src,_) ← IO.ofExcept (source.prepareRoots "swap")
  let l ← IO.ofExcept (Native.Lowering.prepare src "swap" "vv_" true)
  let .ok v := Compiler.Optimization.Exchange.verify l "swap" | throwError "missing array snapshot"
  let unit := v.product.unit
  let wrong := unit.definitions.map fun t =>
    (t.replace "vv_obj_Key old" "vv_obj_Other old").replace "vv_obj_Key item" "vv_obj_Other item"
  if (Compiler.Optimization.Exchange.validate l {unit with definitions := wrong}).isOk then
    throwError "accepted an array snapshot through another record with the same fields"

run_cmd
  let source ← Compiler.load "../../core/tests/integration/linked_calls/exchange-owner.vive"
  let (src,_) ← IO.ofExcept (source.prepareRoots "main")
  let l ← IO.ofExcept (Native.Lowering.prepare src "main" "vv_" true)
  let .ok v := Compiler.Optimization.Exchange.verify l "main" | throwError "missing owner exchange"
  let unit := v.product.unit
  let wrong := unit.definitions.map (·.replace "[UINT64_C(0)]).data;" "[UINT64_C(1)]).data;")
  if (Compiler.Optimization.Exchange.validate l {unit with definitions := wrong}).isOk then
    throwError "accepted the payload pointer of a different resident"

open Compiler.Rendered.Compaction in
run_cmd
  for (path,root) in [("bench/vector-cursor-slice/workload","cursor_owner"),
      ("bench/vector-drain/range","range_trace"),("bench/vector-iteration/trace","iterator_trace"),
      ("std/tests/collections/drains","main")] do
    let source ← Compiler.load ("../../core/" ++ path ++ ".vive")
    let (src,_) ← IO.ofExcept (source.prepareRoots root)
    let req : Compiler.Rendered.Request := {symbol := "vive_cursor"}
    let l := (← IO.ofExcept (req.prepare src root)).lowering
    let product ← IO.ofExcept (Compiler.Rendered.Emitted.read l)
    let idx := C.Scalar.DefinitionIndex.prepare C.Compaction.worker product.unit.definitions
    let drain := Drain.targets l.graph
    let rows := Drain.casesFor idx src root drain
    unless rows.length = drain.length do
      throwError "{root}: unrecognized drain worker"
    for ⟨_,row⟩ in rows do
      if let .ordinary im := row then
        if h : im.input.kind = .discard then
          let stale := im.definition.val.text.replace ((im.implements h).symbol ++ "(&(s1)); ") ""
          if let some w := C.Compaction.worker stale then
            if (Drain.inspect? im.registry l im.input.types im.lookup (im.types.expand w) .discard).isSome then
              throwError "accepted a drain discard that leaks the recovered vector"
    let iter := Into.images idx (Into.sources src l.graph drain)
    for q in l.graph.procs do
      if q.decl.sourceName.startsWith "vector_into_" && !iter.any (·.1 == q.decl.name) then
        throwError "{root}: unrecognized {q.decl.sourceName}"
    for ⟨_,im⟩ in iter do
      if im.input.kind = .view then
        let stale := im.definition.val.text.replace ".read *" ".kept *"
        if let some w := C.Compaction.worker stale then
          if (C.Compaction.Into.certify w (im.input.types.native l) (im.input.kind.native im.input.types l)).isSome then
            throwError "accepted an iterator slice starting before its unread range"
      if im.input.kind = .query (.pop false) then
        let stale := im.definition.val.text.replace ".read++" ".read"
        if let some w := C.Compaction.worker stale then
          if (C.Compaction.Into.certify w (im.input.types.native l) (.take false)).isSome then
            throwError "accepted a front step that left the resident available"
