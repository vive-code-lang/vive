-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.ByteRanges.Guards
import Vive.Core.Native.HostABI.State
import Vive.Core.Native.Object
import Vive.Core.Optimize.LoadRunPlan

namespace Vive.Core.Native.HostABI

private structure Region where
  writable : Bool
  extent : String
  fixed : Bool

private def Region.object (writable : Bool) (x : String) : Region :=
  ⟨writable, s!"{x}, sizeof *{x}", true⟩

private def Region.range (writable : Bool) (extent : String) : Region :=
  ⟨writable, extent, false⟩

private def pairCount (readers writers : Nat) :=
  writers * readers + writers * (writers - 1) / 2

/-- Fixed widths often fold to a single distance test. Only use the index
    for dense sets, accounting for the extra work of ordering each writer.
    This also bounds the generated tests per region on large signatures. -/
private def useIndex (regions : List Region) (results readers writers pairs : Nat) : Bool := Id.run do
  let total := readers + writers
  if pairs ≤ 16 * total then return false
  let fixedReaders := regions.countP fun r => r.fixed && !r.writable
  let fixedWriters := results + regions.countP fun r => r.fixed && r.writable
  let fixed := pairCount fixedReaders fixedWriters
  return fixed + 6 * (pairs - fixed) > 32 * (total + writers)

/-- Only the temporary index is reordered. Argument and result slots stay
    in declaration order. Rows of a nested slice query the same writer set. -/
private def indexedChecks (regions : List Region) (results : List String) (slices : List (Slot × Nat))
    (reject : String → String) : List String :=
  let (writes, reads) := regions.partition Region.writable
  let writers := results.map (Region.object true) ++ writes
  let total := writers.length + reads.length
  let entries := (writers ++ reads).zipIdx.map fun (r,i) =>
    reject s!"!vv_addr_range_open(&regions[{i}], {r.extent})"
  [s!"  vv_addr_range regions[{total}];"] ++ entries ++
    [reject s!"!vv_ranges_apart(regions, {total}, {writers.length})"] ++
    slices.flatMap fun (_,i) =>
      [s!"  for (size_t j = 0; j < n{i}; ++j) " ++ "{",
       "    vv_addr_range row;",
       "  " ++ reject s!"!vv_addr_range_open(&row, p{i}[j].data, p{i}[j].len)",
       "  " ++ reject s!"!vv_reader_apart(regions, {writers.length}, row)", "  }"]

/-- Check the element count before converting it to a byte extent. -/
def invalidSliceShape (layout : Layout) (elem : Ty) (p n : String) : String :=
  s!"{n} > SIZE_MAX / sizeof *{p} || ({n} && (uintptr_t){p} % alignof({layout.ctype elem}))"

/-- The caller owns the supplied storage. Each result occupies a writable place,
    so it must be disjoint from every other result and every nonempty view. -/
def guardHostRanges (layout : Layout) (owned : Std.HashSet Ty) (views : List (Slot × Nat)) (results : List String)
    (wordResults fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc)) (failure : String) : List String := Id.run do
  if views.isEmpty && results.length == 1 then return []
  let wordRange := fun n => (Region.object true n).extent
  let invalid := fun r => "!vv_byte_range_valid(" ++ r ++ ")"
  let overlaps := fun a b => "vv_byte_ranges_overlap(" ++ a ++ ", " ++ b ++ ")"
  let reject := fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";"
  let mut sizeGuards := #[]
  let mut footprints : Array Region := #[]
  for (s,i) in views do
    let p := s!"p{i}"
    let n := s!"n{i}"
    let x := s!"x{i}"
    if isState s.ty then
      sizeGuards := sizeGuards.push (reject s!"(uintptr_t){x} % alignof({stateCarrier s.ty})")
      footprints := footprints.push (.object (!(s.ty matches .ref _)) x)
      continue
    if Snapshot.reads owned s then
      let payload := layout.ctype s.ty.referent
      sizeGuards := sizeGuards.push (reject s!"(uintptr_t){x}.value % alignof({payload})")
      sizeGuards := sizeGuards.push (reject s!"(uintptr_t){x}.domain % alignof(void (*)({payload} *))")
      footprints := (footprints.push (.object false (x ++ ".value"))).push (.object false (x ++ ".domain"))
      continue
    let address := if owned.contains s.ty then some (s.ty, true) else Object.address? s
    if let some (elem, writable) := address then
      let carrier := if owned.contains elem then Snapshot.carrier elem true else layout.ctype elem
      sizeGuards := sizeGuards.push (reject s!"(uintptr_t){x} % alignof({carrier})")
      footprints := footprints.push (.object writable x)
      continue
    match s.ty with
    | .view _ elem | .slice elem =>
      sizeGuards := sizeGuards.push (reject (invalidSliceShape layout elem p n))
      footprints := footprints.push (.range s.ty.isExclusiveView s!"{p}, {n} * sizeof *{p}")
    | .host (.record name) =>
      let root := Region.object false x
      let footprint := layout.viewABI.cBinding?.bind (HostView.C.footprint? · layout.hostViews name x)
      if let some fp := footprint then
        sizeGuards := sizeGuards.push (reject (invalid root.extent))
        for test in fp.invalid do sizeGuards := sizeGuards.push (reject test)
        for range in fp.ranges do footprints := footprints.push (.range false range)
      else footprints := footprints.push root
    | .host (.slice _) =>
      sizeGuards := sizeGuards.push (reject s!"{n} > SIZE_MAX / sizeof *{p}")
      footprints := footprints.push (.range false s!"{p}, {n} * sizeof *{p}")
    | .span =>
      let (helper, bound) := match minimum.filter (·.source == i) with
        | some m => ("vv_word_span_required", ", UINT64_C(" ++ toString (LoadRuns.maximum m.group.reads) ++ ")")
        | none => ("vv_word_span_size", "")
      sizeGuards := (sizeGuards.push s!"  size_t b{i};").push (reject s!"!{helper}({p}, {n}{bound}, &b{i})")
      footprints := footprints.push (.range false s!"{p}, b{i}")
    | _ => footprints := footprints.push (.range (s.ty == .mutbytes) s!"{p}, {n}")
  let spanSizes := sizeGuards.toList
  let regions := footprints.toList
  let readers := regions.countP (!·.writable)
  let writers := regions.length - readers + results.length
  let pairs := pairCount readers writers
  let slices := views.filter (fun (s,_) => s.ty == .slice .bytes)
  -- Across rows, reuse endpoints for variable-size writes. For fixed-size
  -- writes, leave the width constant so the native compiler can fold it.
  let reuse := if slices.isEmpty then regions.length ≥ 2 && pairs > regions.length + results.length
    else views.any (·.1.ty.isExclusiveView)
  let indexed := useIndex regions results.length readers writers pairs
  if indexed && (regions.length != 1 || !slices.isEmpty) then
    return spanSizes ++ indexedChecks regions results slices reject
  if reuse then
    let rangeName := fun name => "range_" ++ name
    let openRange := fun name extent =>
      let r := rangeName name
      ["  vv_addr_range " ++ r ++ ";", reject ("!vv_addr_range_open(&" ++ r ++ ", " ++ extent ++ ")")]
    let checkPair := fun a b => reject ("vv_addr_ranges_overlap(" ++ rangeName a ++ ", " ++ rangeName b ++ ")")
    let outputs := results.map fun name => (name, Region.object true name)
    let inputs := regions.zipIdx.map fun (r, i) => (s!"p{i}", r)
    -- Open each range once. Two objects with fixed widths need only an
    -- unsigned distance test, even when other arguments are slices.
    let checks := fun (args earlierWrites : List (String × Region)) =>
      let rows := ByteRanges.guardRows (·.2.writable) args.reverse
      rows.reverse.flatMap fun ((name, r), prior) =>
        openRange name r.extent ++ (earlierWrites ++ prior).map fun (other, s) =>
          if r.fixed && s.fixed then reject (overlaps s.extent r.extent)
          else checkPair name other
    let flat := spanSizes ++ checks outputs [] ++ checks inputs outputs
    if slices.isEmpty then return flat
    let writes := results ++ inputs.filterMap fun (name, r) =>
      if r.writable then some name else none
    let checkRow := fun (row indent : String) =>
      (openRange "row" s!"{row}.data, {row}.len" ++ writes.map (checkPair "row")).map (indent ++ ·)
    -- Empty rows cannot alias a write. Test two lengths together so sparse
    -- tables skip both address loads. Only the last odd row needs a tail.
    return flat ++ slices.flatMap fun (_,i) =>
      let cursor := s!"at{i}"
      let row := s!"p{i}[{cursor} + j]"
      [s!"  size_t {cursor} = 0;",
       s!"  for (; n{i} - {cursor} >= 2; {cursor} += 2) " ++ "{",
       s!"    if (!(p{i}[{cursor}].len | p{i}[{cursor} + 1].len)) continue;",
       "    for (size_t j = 0; j < 2; ++j) {",
       s!"      if (!{row}.len) continue;"] ++ checkRow row "    " ++
      ["    }", "  }", s!"  for (; {cursor} < n{i}; ++{cursor}) " ++ "{"] ++
      checkRow s!"p{i}[{cursor}]" "  " ++ ["  }"]
  let rows := ByteRanges.guardRows Region.writable regions
  let viewGuards := fun (outRanges : List String) => Id.run do
    let checks := spanSizes ++ rows.flatMap fun (r, partners) =>
      let bounds := invalid r.extent :: outRanges.map (overlaps r.extent)
      reject (String.intercalate " || " bounds) :: partners.map (fun other => reject (overlaps r.extent other.extent))
    if fixedReads && minimum.isNone then
      if let [(arg, i)] := views then
        if arg.ty == .span then
          return ["  if (n" ++ toString i ++ ") {"] ++ checks.map ("  " ++ ·) ++ ["  }"]
    return checks
  let separate := if indexed then spanSizes ++ indexedChecks regions results [] reject
    else
      let guards := (ByteRanges.guardRows (fun _ => true) results).flatMap fun (n, rest) =>
        reject (invalid (wordRange n)) :: rest.map (fun b => reject (overlaps (wordRange n) (wordRange b)))
      guards ++ viewGuards (results.map wordRange)
  unless slices.isEmpty do
    let writes := results.map wordRange ++ (regions.filter Region.writable).map Region.extent
    return separate ++ slices.flatMap fun (_,i) =>
      let extent := s!"p{i}[at].data, p{i}[at].len"
      [s!"  for (size_t at = 0; at < n{i}; ++at) " ++ "{",
       reject (String.intercalate " || " (invalid extent :: writes.map (overlaps extent))), "  }"]
  let [_] := regions | return separate
  if !wordResults || results.length < 3 then return separate
  let some bytes := byteExtent? (8 * results.length) | return separate
  let contiguous := fun (first : String) (rest : List String) =>
    String.intercalate " && " <| rest.zipIdx.map fun (ptr, i) =>
      s!"(uintptr_t){ptr} == (uintptr_t){first} + UINT64_C({8 * (i+1)})"
  let first :: rest := results | return separate
  let last :: prior := results.reverse | return separate
  let group := s!"result_group, UINT64_C({bytes})"
  return ["  const uint64_t *result_group = NULL;",
          s!"  if ({contiguous first rest}) result_group = {first};",
          s!"  else if ({contiguous last prior}) result_group = {last};",
          "  if (vv_byte_range_valid(" ++ group ++ ")) {"] ++
    (viewGuards [group]).map ("  " ++ ·) ++ ["  } else {"] ++
    separate.map ("  " ++ ·) ++ ["  }"]

end Vive.Core.Native.HostABI
