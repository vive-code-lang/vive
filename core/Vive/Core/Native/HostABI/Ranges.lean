-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.ByteRanges.Guards
import Vive.Core.Native.HostABI.State
import Vive.Core.Native.Object
import Vive.Core.Optimize.LoadRunPlan

namespace Vive.Core.Native.HostABI

private inductive Measure where
  | fixed
  | bytes
  | elements (arguments : String)

private structure Region where
  writable : Bool
  extent : String
  measure : Measure

private def Region.fixed (r : Region) := r.measure matches .fixed

private def Region.object (writable : Bool) (x : String) : Region :=
  ⟨writable, s!"{x}, sizeof *{x}", .fixed⟩

private def Region.range (writable : Bool) (extent : String) : Region :=
  ⟨writable, extent, .bytes⟩

private def Region.elements (writable : Bool) (p n ty : String) : Region :=
  ⟨writable, s!"{p}, {n} * sizeof *{p}", .elements s!"{p}, {n}, sizeof *{p}, alignof({ty})"⟩

private def invalidBytes (extent : String) := s!"!vv_byte_range_valid({extent})"

private def Region.invalid (r : Region) : String :=
  match r.measure with
  | .elements args => s!"!vv_element_range_valid({args})"
  | _ => invalidBytes r.extent

private def Region.invalidEndpoints (r : Region) (name : String) : String :=
  match r.measure with
  | .elements args => s!"!vv_element_range_open(&{name}, {args})"
  | _ => s!"!vv_addr_range_open(&{name}, {r.extent})"

/-- A foreign grant uses the same range rule as a typed input at host entry. -/
def invalidElements (layout : Layout) (elem : Ty) (p n : String) : String :=
  (Region.elements false p n (layout.ctype elem)).invalid

private def pairCount (readers writers : Nat) :=
  writers * readers + writers * (writers - 1) / 2

/-- Fixed widths often fold to a single distance test. Only use the index
    for dense sets, accounting for the extra work of ordering each writer.
    This also bounds the generated tests per region on large signatures. -/
private def useIndex (regions : List Region) (results readers writers pairs : Nat) : Bool := Id.run do
  -- With only outputs, every pair needs a test. At 48 destinations
  -- the ordered index already replaces over a thousand comparisons.
  if regions.isEmpty then return results ≥ 48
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
    reject (r.invalidEndpoints s!"regions[{i}]")
  [s!"  vv_addr_range regions[{total}];"] ++ entries ++
    [reject s!"!vv_ranges_apart(regions, {total}, {writers.length})"] ++
    slices.flatMap fun (_,i) =>
      [s!"  for (size_t j = 0; j < n{i}; ++j) " ++ "{",
       "    vv_addr_range row;",
       "  " ++ reject s!"!vv_addr_range_open(&row, p{i}[j].data, p{i}[j].len)",
       "  " ++ reject s!"!vv_reader_apart(regions, {writers.length}, row)", "  }"]

private def overlaps (a b : String) := "vv_byte_ranges_overlap(" ++ a ++ ", " ++ b ++ ")"
private def rejectWhen (failure : String) (profiled : Bool) (test : String) :=
  let branch := if profiled then "VV_IF_INVALID(" else "if ("
  "  " ++ branch ++ test ++ ") return " ++ failure ++ ";"

private def openRange (reject : String → String) (name : String) (r : Region) :=
  ["  vv_addr_range " ++ name ++ ";", reject (r.invalidEndpoints name)]

private def checkPair (reject : String → String) (a b : String) :=
  reject ("vv_addr_ranges_overlap(" ++ a ++ ", " ++ b ++ ")")

private structure InputRegions where
  invalid : List String
  regions : List Region
  setup : List String := []

private def InputRegions.checks (input : InputRegions) (reject : String → String) :=
  input.setup ++ input.invalid.map reject

private def inputRegions (layout : Layout) (owned : Std.HashSet Ty) (minimum : Option (LoadRuns.EntryMinimum proc))
    (s : Slot) (i : Nat) : InputRegions := Id.run do
  let p := s!"p{i}"
  let n := s!"n{i}"
  let x := s!"x{i}"
  let unaligned := fun name ty => s!"(uintptr_t){name} % alignof({ty})"
  let input := fun invalid regions => {invalid,regions : InputRegions}
  if isState s.ty then
    return input [unaligned x (stateCarrier s.ty)] [.object (!(s.ty matches .ref _)) x]
  if Snapshot.reads owned s then
    let ty := layout.ctype s.ty.referent
    let value := x ++ ".value"
    let domain := x ++ ".domain"
    return input [unaligned value ty, unaligned domain s!"void (*)({ty} *)"]
      [.object false value, .object false domain]
  let address := if s.ty matches .named .. | .array .. then some (s.ty, true) else Object.address? s
  if let some (elem, writable) := address then
    let carrier := if owned.contains elem then Snapshot.carrier elem true else layout.ctype elem
    return input [unaligned x carrier] [.object writable x]
  match s.ty.octetCarrier with
  | .view _ elem | .slice elem =>
    return input [] [.elements s.ty.isExclusiveView p n (layout.ctype elem)]
  | .host (.record name) =>
    let root := Region.object false x
    if let some fp := layout.viewABI.cBinding?.bind (HostView.C.footprint? · layout.hostViews name x) then
      return input (root.invalid :: fp.invalid) (fp.ranges.map (.range false))
    return input [] [root]
  | .host (.slice _) =>
    return input [s!"{n} > SIZE_MAX / sizeof *{p}"] [.range false s!"{p}, {n} * sizeof *{p}"]
  | .span =>
    let (helper, bound) := match minimum.filter (·.source == i) with
      | some m => ("vv_rt_word_span_required", ", UINT64_C(" ++ toString (LoadRuns.maximum m.group.reads) ++ ")")
      | none => ("vv_rt_word_span_size", "")
    return ⟨[s!"!{helper}({p}, {n}{bound}, &b{i})"], [.range false s!"{p}, b{i}"], [s!"  size_t b{i};"]⟩
  | _ => return input [] [.range s.ty.isExclusiveView s!"{p}, {n}"]

/-- The caller owns the supplied storage. Each result occupies a writable place,
    so it must be disjoint from every other result and every nonempty view. -/
def guardHostRanges (layout : Layout) (owned : Std.HashSet Ty) (views : List (Slot × Nat)) (results : List String)
    (wordResults fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc)) (failure : String) : List String := Id.run do
  if views.isEmpty && results.length == 1 then return []
  -- Byte-sized links are cheaper than hundreds of fixed-width comparisons.
  if views.isEmpty && wordResults && results.length ≥ 24 && results.length < UInt8.size then
    return ["  uint64_t *const words[] = {" ++ String.intercalate ", " results ++ "};",
      s!"  vv_addr_range ranges[{results.length}];",
      s!"  if (!vv_rt_word_results_apart(words, {results.length}, ranges)) return {failure};"]
  let wordRange := fun n => (Region.object true n).extent
  let groups := views.map fun (s,i) => inputRegions layout owned minimum s i
  let regions := groups.flatMap (·.regions)
  let readers := regions.countP (!·.writable)
  -- A fixed input checked against a variable peer adds both shape and
  -- alias branches. Compounding their miss estimates can make the
  -- entire worker appear cold. Profile this preflight as one contract.
  let mixed := readers < regions.length && regions.any Region.fixed && regions.any (!·.fixed)
  let reject := rejectWhen failure mixed
  let spanSizes := groups.flatMap (·.checks reject)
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
    let openRange := fun name r => openRange reject (rangeName name) r
    let checkPair := fun a b => checkPair reject (rangeName a) (rangeName b)
    let outputs := results.map fun name => (name, Region.object true name)
    let inputs := regions.zipIdx.map fun (r, i) => (s!"p{i}", r)
    -- Open each range once. Two objects with fixed widths need only an
    -- unsigned distance test, even when other arguments are slices.
    let checks := fun (args earlierWrites : List (String × Region)) =>
      let rows := ByteRanges.guardRows (·.2.writable) args.reverse
      rows.reverse.flatMap fun ((name, r), prior) =>
        openRange name r ++ (earlierWrites ++ prior).map fun (other, s) =>
          if r.fixed && s.fixed then reject (overlaps s.extent r.extent)
          else checkPair name other
    let flat := spanSizes ++ checks outputs [] ++ checks inputs outputs
    if slices.isEmpty then return flat
    let writes := results ++ inputs.filterMap fun (name, r) =>
      if r.writable then some name else none
    let checkRow := fun (row indent : String) =>
      (openRange "row" (.range false s!"{row}.data, {row}.len") ++ writes.map (checkPair "row")).map (indent ++ ·)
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
      let bounds := r.invalid :: outRanges.map (overlaps r.extent)
      reject (String.intercalate " || " bounds) :: partners.map (fun other => reject (overlaps r.extent other.extent))
    if fixedReads && minimum.isNone then
      if let [(arg, i)] := views then
        if arg.ty == .span then
          return ["  if (n" ++ toString i ++ ") {"] ++ checks.map ("  " ++ ·) ++ ["  }"]
    return checks
  let separate := if indexed then spanSizes ++ indexedChecks regions results [] reject
    else
      let extents := results.map wordRange
      let checks := (ByteRanges.guardRows (fun _ => true) extents).map fun (r, rest) =>
        (reject (invalidBytes r), rest.map fun other => reject (overlaps r other))
      -- With only results, the native compiler can combine the fixed-width
      -- validity tests. In a view wrapper, keep each region with its peers
      -- so the fallback does not lengthen the path for contiguous results.
      if views.isEmpty then checks.map Prod.fst ++ checks.flatMap Prod.snd
      else checks.flatMap (fun (valid, peers) => valid :: peers) ++ viewGuards extents
  unless slices.isEmpty do
    let writes := results.map wordRange ++ (regions.filter Region.writable).map Region.extent
    return separate ++ slices.flatMap fun (_,i) =>
      let extent := s!"p{i}[at].data, p{i}[at].len"
      [s!"  for (size_t at = 0; at < n{i}; ++at) " ++ "{",
       reject (String.intercalate " || " (invalidBytes extent :: writes.map (overlaps extent))), "  }"]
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

/-- For a previously admitted frame, disjointness among unchanged ranges
    still holds. A changed reader needs separation only from the writers.
    The bind always installs the actual pointers supplied by the caller. -/
def bindRanges (layout : Layout) (owned : Std.HashSet Ty) (views : List (Slot × Nat)) (results : List String)
    (fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc))
    (same : Std.HashMap String String) : List String := Id.run do
  let outputs := "frame" :: results
  let clear := "  frame->owner = 0;"
  let reject := rejectWhen "false" false
  let groups := views.map fun (s,i) => ((s,i), inputRegions layout owned minimum s i)
  let (mutable,shared) := groups.partition fun (_,g) => g.regions.any (·.writable)
  let writes := outputs.map (Region.object true) ++ mutable.flatMap (·.2.regions)
  let regions := groups.flatMap (·.2.regions)
  let readers := regions.countP (!·.writable)
  -- Rows in a descriptor table have addresses of their own. Retain the
  -- recursive check there and the sorted index for dense signatures.
  if readers == 0 || views.any (·.1.ty == .slice .bytes) ||
      useIndex regions outputs.length readers writes.length (pairCount readers writes.length) then
    return clear :: guardHostRanges layout owned views outputs false fixedReads minimum "false"
  let stable := results ++ mutable.map (fun ((_,i),_) => s!"x{i}")
  let keep := "frame->owner == (uintptr_t)frame" :: stable.map (same[·]!)
  -- Keep variable endpoints available to every changed reader. Constant
  -- widths still admit the shorter distance test between two objects.
  let span := fun (r : Region) (i : Nat) =>
    if r.fixed then s!"vv_object_range({r.extent})" else s!"range_{i}"
  let check := fun ((r,i) : Region × Nat) ((s,j) : Region × Nat) =>
    if r.fixed && s.fixed then reject (overlaps r.extent s.extent)
    else checkPair reject (span r i) (span s j)
  let admit := fun ((r,i) : Region × Nat) =>
    if r.fixed then [reject r.invalid] else openRange reject (span r i) r
  let (fixed,dynamic) := mutable.partition fun (_,g) => g.regions.all (·.fixed)
  let ws := writes.zipIdx
  let openWrites := dynamic.flatMap (·.2.checks reject) ++ (ws.filter (!·.1.fixed)).flatMap admit
  let first := fixed.flatMap (·.2.checks reject) ++ (ByteRanges.guardRows (·.1.writable) ws.reverse).reverse.flatMap
    fun (w,prior) => (if w.1.fixed then admit w else []) ++ prior.map (check w)
  let each := shared.flatMap fun ((_,i),g) =>
    let ranges := (g.regions.zipIdx writes.length).flatMap fun r => admit r ++ ws.map (check r)
    ["  if (!reuse || !(" ++ same[s!"x{i}"]! ++ ")) {"] ++
      (g.checks reject ++ ranges).map ("  " ++ ·) ++ ["  }"]
  return ["  const bool reuse = " ++ String.intercalate " && " keep ++ ";", clear] ++
    openWrites ++ ["  if (!reuse) {"] ++ first.map ("  " ++ ·) ++ ["  }"] ++ each

end Vive.Core.Native.HostABI
