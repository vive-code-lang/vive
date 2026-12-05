import Vive.Core.Requirements.Structural
import Vive.Identifier
import Vive.Core.OwnerHeaders.Effects
import Vive.Core.ByteLayout
import Vive.Core.ByteRanges.Guards
import Vive.Core.CLayout.Types
import Vive.Core.Native.HostABI.State
import Vive.Core.Native.HostABI.Snapshot
import Vive.Core.Native.HostABI.Publication
import Vive.Core.Native.Module
import Vive.Core.Native.Object
import Vive.Core.Native.Target
import Vive.Core.Optimize.LoadRunPlan
import Vive.Core.ScalarInputs

/-! Host signatures, argument checks and result publication for native value exports. -/
namespace Vive.Core.Native

namespace HostABI

/-- An exported loan must refer to storage the caller still owns after
    success. A worker copy of a value parameter ends with the call. -/
private def checkLenders (d : Proc) (byValue : Bool) : Result Unit := do
  let loans := d.args.filter fun s => !s.live && s.ty.isLoan
  if loans.isEmpty then return
  let live := Std.HashSet.ofList d.yes
  let lenders := Std.HashSet.ofList <| d.args.filterMap fun s =>
    if s.live && live.contains s.name && (s.ty matches .ref _ | .slice _ | .slots _ | .buf _)
    then some s.name else none
  for s in loans do
    if byValue || isState s.ty || s.ty == .slice .bytes then
      throw "a native loan result needs the status ABI and a C object element"
    if s.roots.isEmpty || !s.roots.all lenders.contains then
      throw s!"borrowed result '{s.name}' needs a retained host lender"

/-- A by-value parameter cannot publish writes to the caller's place. -/
def checkEdits (m : Module) (entry : CheckedProc) : Result Unit := do
  let d := entry.decl
  let args := d.args.toArray
  for (s,i) in args.zipIdx do
    let some (.edit _) := s.binding | continue
    if s.ty.isScalar && !ScalarInputs.acceptsReadOnly m.graph entry i then
      let site := s.location.getD d.location
      throw s!"{site}: '{d.sourceName}': native export passes edit input '{s.name}' by value. Use 'val' for a local copy. To expose the edit, export a wrapper that returns the updated value."
  for i in d.requiredReadOnly do
    let s := args[i]!
    unless s.ty matches .named .. | .array .. do continue
    if (m.effects.summary d.name args.size).during.descriptors.testBit i then
      let site := s.location.getD d.location
      throw s!"{site}: '{d.sourceName}': native export passes '{s.name}' by value and may lose edits. Declare 'edit {s.name}' to update the caller's object or 'val {s.name}' to work on a copy."

private def isSymbol (s : String) : Bool :=
  s.startsWith "vive_" && s.length > 5 && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- The live inputs of an admitted host entry, in parameter order. -/
inductive Input where
  | boolean (index : Nat)
  | object (index : Nat) (ty : Ty)
  | address (index : Nat) (ty : Ty) (writable : Bool)
  | host (index : Nat) (kind : HostView.Kind)
  | span (index : Nat)
  | bytes (index : Nat) (writable : Bool)

private def hostInput? (s : Slot) (i : Nat) : Option Input :=
  if !s.live then none
  else if s.ty == .boolean then some (.boolean i)
  else if let .host kind := s.ty then some (.host i kind)
  else if s.ty == .span then some (.span i)
  else if s.ty.isByteView then some (.bytes i (s.ty == .mutbytes))
  else if isState s.ty then some (.object i s.ty)
  else if let some (ty, writable) := Object.address? s then some (.address i ty writable)
  else some (.object i s.ty)

private def Input.parameter (layout : Layout) (hidden : Std.HashSet Ty) : Input → Parameter
  | .boolean i => .single "bool " s!"x{i}"
  | .host i (.record name) => .single (layout.ctype (.host (.record name))) s!"x{i}"
  | .host i .text => .range "const uint8_t" i true
  | .host i (.slice elem) =>
    .range ("const " ++ HostView.C.elementType layout.namePrefix elem layout.viewABI.cBinding?) i
  | .address i e w =>
    if !w && !layout.isPublicObject e then Snapshot.parameter e true s!"x{i}"
    else .pointer ((if w then "" else "const ") ++ layout.ctype e ++ " *") s!"x{i}"
  | .object i (.view w e) => .range ((if w then "" else "const ") ++ layout.ctype e) i
  | .object i (.slice e) => .range ("const " ++ layout.ctype e) i
  | .object i ty =>
    if isState ty then stateParameter layout hidden ty i else .single (layout.ctype ty ++ " ") s!"x{i}"
  | .span i => .range "const uint64_t" i
  | .bytes i w => .range (if w then "uint8_t" else "const uint8_t") i true

private def Lane.parameter (layout : Layout) (lane : Lane) : Parameter :=
  match lane.carrier with
  | .slice elem => .wrapped "vv_slice *" s!"::vive::borrowed::slice<{layout.ctype elem}>" lane.name
  | .ref elem => .pointer s!"const {layout.ctype elem} **" lane.name
  | ty =>
    if layout.isPublicObject ty then .pointer (layout.ctype ty ++ " *") lane.name
    else Snapshot.parameter ty false lane.name

structure ValueSignature where
  inputs : List Input
  fields : List (String × String)
  objects : List String

private structure Region where
  writable : Bool
  extent : String
  fixed : Bool

private def Region.object (writable : Bool) (x : String) : Region :=
  ⟨writable, s!"{x}, sizeof *{x}", true⟩

private def Region.range (writable : Bool) (extent : String) : Region :=
  ⟨writable, extent, false⟩

/-- The caller owns the supplied storage. Each result occupies a writable place,
    so it must be disjoint from every other result and every nonempty view. -/
private def guardHostRanges (layout : Layout) (views : List (Slot × Nat)) (results : List String)
    (wordResults fixedReads : Bool) (minimum : Option (LoadRuns.EntryMinimum proc)) (failure : String) : List String := Id.run do
  if views.isEmpty && results.length == 1 then return []
  let wordRange := fun n => (Region.object true n).extent
  let invalid := fun r => "!vv_byte_range_valid(" ++ r ++ ")"
  let overlaps := fun a b => "vv_byte_ranges_overlap(" ++ a ++ ", " ++ b ++ ")"
  let reject := fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";"
  let resultRows := ByteRanges.guardRows (fun _ => true) results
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
    if let some (elem, writable) := Object.address? s then
      sizeGuards := sizeGuards.push (reject s!"(uintptr_t){x} % alignof({layout.ctype elem})")
      footprints := footprints.push (.object writable x)
      continue
    match s.ty with
    | .view _ elem | .slice elem =>
      sizeGuards := sizeGuards.push (reject s!"{n} > SIZE_MAX / sizeof *{p} || ({n} && (uintptr_t){p} % alignof({layout.ctype elem}))")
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
  let rows := ByteRanges.guardRows Region.writable regions
  let pairs := resultRows.foldl (fun n row => n + row.2.length) 0 +
    rows.foldl (fun n row => n + results.length + row.2.length) 0
  let slices := views.filter (fun (s,_) => s.ty == .slice .bytes)
  -- Across rows, reuse endpoints for variable-size writes. For fixed-size
  -- writes, leave the width constant so the native compiler can fold it.
  let reuse := if slices.isEmpty then regions.length ≥ 2 && pairs > regions.length + results.length
    else views.any (·.1.ty.isExclusiveView)
  if reuse then
    let rangeName := fun name => "range_" ++ name
    let openRange := fun name extent =>
      let r := rangeName name
      ["  vv_addr_range " ++ r ++ ";", reject ("!vv_addr_range_open(&" ++ r ++ ", " ++ extent ++ ")")]
    let checkPair := fun a b => reject ("vv_addr_ranges_overlap(" ++ rangeName a ++ ", " ++ rangeName b ++ ")")
    let viewName := fun (i : Nat) => "p" ++ toString i
    -- Validate each pair as soon as both endpoints are available.
    let words := ByteRanges.guardRows (fun _ => true) results.reverse
    let inputs := ByteRanges.guardRows (fun (r, _) => r.writable) regions.zipIdx.reverse
    -- With only fixed widths, each overlap is one unsigned distance
    -- comparison. Otherwise share the endpoints needed by variable ranges.
    let fixed := regions.all Region.fixed
    let pair := fun current extent previous before =>
      if fixed then reject (overlaps before extent) else checkPair current previous
    let wordChecks := words.reverse.flatMap fun (name, prior) =>
      let extent := wordRange name
      openRange name extent ++ prior.map (fun p => pair name extent p (wordRange p))
    let inputChecks := inputs.reverse.flatMap fun ((r, i), prior) =>
      let name := viewName i
      openRange name r.extent ++ results.map (fun p => pair name r.extent p (wordRange p)) ++
        prior.map fun (other, j) => pair name r.extent (viewName j) other.extent
    let flat := spanSizes ++ wordChecks ++ inputChecks
    if slices.isEmpty then return flat
    let writes := results ++ regions.zipIdx.filterMap fun (r,i) =>
      if r.writable then some (viewName i) else none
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
  let viewGuards := fun (outRanges : List String) => Id.run do
    let checks := spanSizes ++ rows.flatMap fun (r, partners) =>
      let bounds := invalid r.extent :: outRanges.map (overlaps r.extent)
      reject (String.intercalate " || " bounds) :: partners.map (fun other => reject (overlaps r.extent other.extent))
    if fixedReads && minimum.isNone then
      if let [(arg, i)] := views then
        if arg.ty == .span then
          return ["  if (n" ++ toString i ++ ") {"] ++ checks.map ("  " ++ ·) ++ ["  }"]
    return checks
  let guards := resultRows.flatMap fun (n, rest) =>
    reject (invalid (wordRange n)) :: rest.map (fun b => reject (overlaps (wordRange n) (wordRange b)))
  let separate := guards ++ viewGuards (results.map wordRange)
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

/-- The C++ owner carries integer addresses, never loans. The first entry
    is the owner's own address so relocating it invalidates separation. -/
private structure CallSite where
  words : Nat := 0
  miss : Array String := #[]
  remember : Array String := #[]

private def CallSite.add (p : CallSite) (addr : String) (count : Option String := none)
    (exact := false) : CallSite :=
  let base := s!"(uintptr_t){addr}"
  let saved := s!"site->ranges[{p.words}]"
  let changed := s!"{base} != {saved}"
  let remember := p.remember.push s!"    {saved} = {base};"
  match count with
  | none => ⟨p.words + 1, p.miss.push changed, remember⟩
  | some n =>
    let limit := s!"site->ranges[{p.words+1}]"
    let miss := if exact then s!"({changed} || {n} != {limit})"
                else s!"({n} && ({changed} || {n} > {limit}))"
    ⟨p.words + 2, p.miss.push miss, remember.push s!"    {limit} = {n};"⟩

private def CallSite.plan (views : List (Slot × Nat)) (results : List String)
    (minimum : Option Nat) : CallSite := Id.run do
  let mut site := ({} : CallSite).add "site"
  for (s,i) in views do
    if (Object.address? s).isSome || isState s.ty then
      site := site.add s!"x{i}"
    else
      -- A specialized worker may rely on a minimum span length.
      site := site.add s!"p{i}" (some s!"n{i}") (minimum == some i)
  for output in results do site := site.add output
  return site

private def CallSite.checks (p : CallSite) (checks : List String) : List String :=
  ["  if (" ++ String.intercalate " || " p.miss.toList ++ ") {"] ++
    checks.map ("  " ++ ·) ++ p.remember.toList ++ ["  }"]

private def CallSite.name (symbol : String) := "vv_ranges_" ++ symbol

private def CallSite.storage (p : CallSite) (symbol : String) (cpp : Bool) :=
  "struct " ++ CallSite.name symbol ++ " { " ++ (if cpp then "private: " else "") ++
    s!"uintptr_t ranges[{p.words}]" ++ (if cpp then "{}" else "") ++ "; };"

private def CallSite.header (p : CallSite) (symbol signature : String) :=
  String.intercalate "\n" [
    s!"#if defined(__cplusplus) && !defined(VV_CALL_SITE_{symbol})",
    s!"#define VV_CALL_SITE_{symbol}",
    "extern \"C++\" { namespace vive {",
    "#ifndef VV_CALL_SITE_DECLARED", "#define VV_CALL_SITE_DECLARED",
    "template<auto Entry, class = decltype(Entry)> class call_site;", "#endif",
    "namespace detail {", p.storage symbol true, "extern \"C\" " ++ signature ++ ";", "}",
    "template<class... Args> class call_site<&" ++ symbol ++ ", bool (*)(Args...)> {",
    "    detail::" ++ CallSite.name symbol ++ " ranges_;",
    "public:",
    "    bool operator()(Args... args) noexcept {",
    s!"        return detail::vv_site_{symbol}(&ranges_, args...);",
    "    }", "};", "} }", "#endif", ""]

structure Interface where
  signature : String
  typedHeader : Option String := none
  emitHeader : Bool := false
  rustBinding : Option String := none
  valueSignature : Option ValueSignature := none

def Interface.declaration (i : Interface) := i.signature ++ ";"

private def definition (entry : Proc) (embedded : Bool) (signature : String) : String :=
  -- A separately linked worker owns dispatch in its own translation unit.
  if embedded || (entry.nativeLeaf matches some (.linked _)) then signature else specialize signature

def Interface.publicHeader (i : Interface) : String :=
  i.typedHeader.getD (resultIncludes ++ cLinkage i.declaration)

def Interface.header (i : Interface) : Option String :=
  if i.emitHeader then i.typedHeader else none

structure Wrapper extends Interface where
  code : String
  inlineBorrowed : String := ""
  snapshots : List Ty := []

private def resultTypeStart (symbol : String) : String :=
  let guard := "VV_RESULT_TYPE_" ++ symbol
  String.intercalate "\n" ["#ifndef " ++ guard, "#define " ++ guard, "struct " ++ symbol ++ "_result {", "  bool ok;", ""]

def resultType (symbol : String) (fields : List String) :=
  resultTypeStart symbol ++ String.intercalate "\n" (fields ++ ["};", "#endif", ""])

def resultHeaderStart (symbol : String) : String := resultIncludes ++ resultTypeStart symbol

def hostHeaderStart (symbol : String) := s!"#ifndef VV_HOST_API_{symbol}\n#define VV_HOST_API_{symbol}\n"

def bankFrame (n : Nat) : List String × String :=
  let banks := if n == 0 then "NULL" else "(struct vive_row *[]){" ++
    String.intercalate ", " ((List.range n).map fun i => s!"&rows[{i}]") ++ "}"
  ([s!"  struct vive_row rows[{max 1 n}];",s!"  vive_init(rows, {n});"], banks)

private def acquisition (banked workspace : Bool) : String × List String :=
  let acquire := if workspace then "vv_workspace_snapshot(&x0, workspace, data, count)" else "vv_owner_from(&x0, data, count)"
  if banked then
    ("!vive_allocation_allowed(&rows[0], count) || !" ++ acquire, ["  vv_issue_owner(&rows[0], &x0);"])
  else if workspace then
    ("!vv_admits_allocation(0, 0) || !" ++ acquire, ["#ifdef VV_OBSERVE_OWNERS", "  x0.issued = true;", "#endif"])
  else ("!vv_copy_entry_owner(&x0, data, count)", [])

def copiedRegion (call : String) (mayFault banked workspace : Bool) (dispose : List String) : Mask.Region where
  refusal := some (acquisition banked workspace).1
  prepare := (acquisition banked workspace).2
  invoke := "  int status = " ++ call ++ ";"
  retire :=
    ((if mayFault then "  if (status >= 0) " else "  ") ++
     (if workspace then "vv_owner_receipt(&x0);" else "vv_owner_drop(&x0);")) :: dispose
  publish := ["  ok = status == 1;", "  if (ok) *result = x1;"]

def copiedFinish (call : String) (protect mayFault banked workspace : Bool) (dispose : List String) :=
  let region := copiedRegion call mayFault banked workspace dispose
  if protect then Mask.render (Mask.parent "false" "ok" region)
  else String.intercalate "\n" (["  if (" ++ (acquisition banked workspace).1 ++ ") return false;"] ++
    region.prepare ++ [region.invoke] ++ region.retire ++
    ["  if (status != 1) return false;", "  *result = x1;", "  return true;"])

/-- The copied-owner ABI lends a private word buffer to the procedure and
    publishes its word only on success. Either ordinary exit returns custody. -/
def copiedBuffer (layout : Layout) (entry : Proc) (symbol target : String)
    (protect mayFault ieee embedded byValue workspace : Bool) (frames : Frames) : Result Wrapper := do
  let banked := frames.banked entry.name
  if byValue then throw "copied-buffer exports publish one word through a result pointer"
  entry.checkHostEntry (entry.args.take 2)
  let owner :: result :: scratch := entry.args | throw "buffer export needs an owner and a vacant word result"
  unless entry.params.isEmpty && owner.live && owner.ty == .owner && !result.live && result.ty == .word &&
    scratch.all (!·.live) do throw "buffer export needs an owner, a vacant word and vacant scratch"
  for ok in [true,false] do
    unless entry.liveOnExit ok owner && entry.liveOnExit ok result && scratch.all (!entry.liveOnExit ok ·) do
      throw "both exits of a buffer export must return its owner and result with vacant scratch"
  let args := entry.args.zipIdx
  let (bankInit, bankArgs) := if banked then
      let (init, banks) := bankFrame args.length
      (init, [banks])
    else ([], [])
  let actuals := bankArgs ++ args.map (fun (_,i) => s!"&x{i}")
  let invoke := target ++ "(" ++ String.intercalate ", " actuals ++ ")"
  let dispose := if banked then frames.dispose entry.name "rows" 0 args.length else []
  let finish := copiedFinish invoke protect mayFault banked workspace dispose
  let lines := ["  if (!result || (count && !data)) return false;"] ++
    (if ieee then ["  if (!vv_ieee_admitted()) return false;"] else []) ++ bankInit ++
    args.map (fun (s,i) => "  " ++ layout.ctype s.ty ++ s!" x{i};")
  let signature := (if embedded then "static inline " else "") ++ "bool " ++ symbol ++ "(" ++ (if workspace then "vv_word_workspace *workspace, " else "") ++ "const uint64_t *data, size_t count, uint64_t *result)"
  let typedHeader := if workspace then
    some (hostHeaderStart symbol ++ "#include \"vive_frame.h\"\n" ++ cLinkage (signature ++ ";") ++ "#endif\n") else none
  return {code := definition entry embedded signature ++ " {\n" ++ String.intercalate "\n" lines ++ "\n" ++ finish ++ "\n}",
          signature, typedHeader, emitHeader := !embedded}

def checkSymbol (symbol : String) (runtimeLinked : Bool) : Result Unit := do
  unless isSymbol symbol do throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  if runtimeLinked then
    let runtime := ["procedure", "ctz", "copy", "init", "dispose", "allocate", "grow", "release",
      "forget_saved", "save", "restore", "init_private", "issue", "retire", "heap_enabled", "allocation_allowed", "allocation_policy",
      "swap_banks", "copy_cells", "record_receipt", "collect_receipts", "fork", "blocking_fork", "parallel",
      "branch", "cancel", "ack", "delivered", "channel_io_ok", "config", "report_rows", "report"]
    if runtime.contains (symbol.drop 5) then throw s!"export symbol '{symbol}' is reserved by the native runtime"

private def hasDescriptor (ty : Ty) : Bool :=
  ty.isMemoryView || ty matches .view .. | .slice _ | .host .text | .host (.slice _)

def workerCall (m : Module) (name : String) (formals : List (Slot × Nat))
    (banks : String) (prepared := false) : String :=
  let values := m.inputs.getD name []
  let slots := formals.map fun (s, i) =>
    if isState s.ty then stateArgument s.ty i (values.contains i)
    else if (Snapshot.type? m.layout s).isSome then Snapshot.argument i s.live (values.contains i)
    else
      let place := if prepared && s.live && hasDescriptor s.ty then s!"frame->x{i}" else s!"x{i}"
      if Object.edited s || values.contains i then place else "&" ++ place
  let args := (if m.frames.banked name then [banks] else []) ++ slots
  m.symbol name ++ "(" ++ String.intercalate ", " args ++ ")"

/-- Emit the host checks and publish the results after a successful call. -/
def exportWrapper (module : Module) (proc : CheckedProc) (symbol : String)
    (protectCancellation embedded byValue : Bool) (workspace := false)
    (invalidInputs : List String := []) (form : Form := .ordinary) : Result Wrapper := do
  let layout := module.layout
  let target := module.symbol proc.decl.name
  let mayFault := module.faulty.contains proc.decl.name
  let banked := module.frames.banked proc.decl.name
  let entry := proc.decl
  checkEdits module proc
  checkLenders entry byValue
  checkSymbol symbol (banked || entry.args.head?.any fun s => s.live && s.ty == .owner)
  if entry.args.head?.any (fun s => s.live && s.ty == .owner) then
    if workspace && (mayFault || !OwnerHeaders.fixed proc 0) then
      throw "workspace input requires a stable owner header and ordinary exits"
    return ← copiedBuffer layout entry symbol target protectCancellation mayFault module.fpEnvironment embedded byValue workspace module.frames
  if workspace then throw "workspace export requires a copied owner input"
  let outputs ← entry.hostSuccessResults true
  let states := stateSlots entry
  for (s,_) in states do checkState module.graph entry s byValue
  let args := entry.args.zipIdx
  let publication := Publication.ofSlots symbol byValue outputs
  let residents := states.filterMap fun (s,_) => match s.ty.referent with
    | .buf elem => some elem
    | _ => none
  let opaqueElems := residents.eraseDups.filter (!exposedElement module.graph.records ·)
  let hidden := Std.HashSet.ofList (opaqueElems.map Ty.buf)
  let exposed := if hidden.isEmpty then args else args.filter fun (s,_) => !hidden.contains s.ty.referent
  let snaps := (exposed.filterMap fun (s,_) => Snapshot.type? layout s).eraseDups
  let snapshotStates := String.join (snaps.map (Snapshot.state layout))
  let (objects,rustObjects) ← Snapshot.objects module.graph layout byValue snaps exposed
  let objects := objects ++ opaqueDeclarations opaqueElems
  let inputs := args.filterMap fun (s,i) => hostInput? s i
  let views := args.filter fun (s,_) =>
    s.live && (s.ty.isMemoryView || s.ty.isHostBorrow || Object.isView s.ty || Object.edited s || isState s.ty)
  let descriptors := views.filterMap fun (s,i) => Id.run do
    if let .view w _ := s.ty then
      let ty := if w then "uint8_t" else "const uint8_t"
      return some ("  " ++ layout.ctype s.ty ++ s!" x{i} = " ++ "{ " ++ s!"({ty} *)p{i}, n{i}" ++ " };")
    unless hasDescriptor s.ty do return none
    let n := toString i
    return some ("  " ++ layout.ctype s.ty ++ " x" ++ n ++ " = { p" ++ n ++ ", n" ++ n ++ " };")
  let (bankInit,banks) := bankFrame args.length
  let dispatch := !protectCancellation && form == .bound .dispatch
  let execute := form == .bound .execute
  let part := if dispatch then BoundPart.dispatch else if execute then .execute else .whole
  let invocation := workerCall module entry.name args banks form.prepared
  let state := stateBinding layout states (module.inputs.getD entry.name []) mayFault part
  let status := Publication.Status.of mayFault (!state.retire.isEmpty)
  let values := module.inputs.getD entry.name []
  let locals := args.flatMap fun (s,i) => Snapshot.localArg layout s i (values.contains i)
  let ret := publication.resultType.getD "bool"
  let results := publication.pointers.map (·.name)
  let minimum := if module.fixedReads then LoadRuns.entryMinimum? proc else none
  let site := if form == .site then some (CallSite.plan views results (minimum.map (·.source))) else none
  let symbolName := if form == .site then "vv_site_" ++ symbol else symbol
  let abi := inputs.map (Input.parameter layout hidden) ++ publication.pointers.map (Lane.parameter layout)
  let params := (site.toList.map fun _ => "struct " ++ CallSite.name symbol ++ " *site") ++ abi.flatMap Parameter.c
  let signature := (if embedded then "static inline " else "") ++ ret ++ " " ++ symbolName ++ "(" ++ cParameters params ++ ")"
  let typeDecl := if byValue then
    resultType symbol (publication.fields.map fun l => "  " ++ layout.ctype l.carrier ++ " " ++ l.name ++ ";")
    else ""
  let failure := publication.decline
  let dispose := if banked then module.frames.dispose entry.name "rows" 0 args.length else []
  let finish := publication.finish status invocation protectCancellation banked (state.retire ++ dispose)
  let checksBySlot ← args.mapM fun (s,i) => do
    if isState s.ty then return []
    if s.live then
      if let some t := Snapshot.type? layout s then return Snapshot.inputChecks module.graph t i failure
    let checks ← Object.inputChecks module.graph s i failure
    if form.prepared && !checks.isEmpty then
      if let .slice elem := s.ty then
        let ty := layout.ctype elem
        return [s!"  const {ty} *p{i} = (const {ty} *)frame->x{i}.data;",
                s!"  size_t n{i} = frame->x{i}.len;"] ++ checks
    return checks
  let refinements := checksBySlot.flatten
  let values := (invalidInputs.map fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";") ++
    (if module.fpEnvironment then ["  if (!vv_ieee_admitted()) return " ++ failure ++ ";"] else [])
  let binding := state.prepare ++ (if banked then bankInit else [])
  if form.prepared then
    let slots := entry.args.toArray
    let b := BoundFrame.ofParams symbol abi fun i => layout.ctype slots[i]!.ty
    let ranges := guardHostRanges layout views ("frame" :: results) false module.fixedReads minimum failure
    let prepare := ["  frame->owner = 0;"] ++ ranges ++ descriptors ++ b.save ++
      ["  frame->owner = (uintptr_t)frame;", "  return true;"]
    let bind := b.bindSignature ++ " {\n" ++ String.intercalate "\n" prepare ++ "\n}\n"
    let live := ["  if (frame->owner != (uintptr_t)frame) return false;"]
    let admit := values ++ refinements
    let code := if dispatch then
        let used := Std.HashSet.ofList <| (args.zip checksBySlot).filterMap fun ((s,i),checks) =>
          if isState s.ty || !checks.isEmpty then some s!"x{i}" else none
        let run := live ++ b.load used.contains ++ admit ++ state.prepare
        snapshotStates ++ b.storage ++ "\nextern " ++ b.executeSignature ++ ";\n" ++ bind ++ b.runSignature ++
          " {\n" ++ String.intercalate "\n" run ++ "\n" ++ b.forward
      else
        let head := if execute then definition entry false b.executeSignature
                    else bind ++ definition entry false b.runSignature
        let run := (if execute then b.load else live ++ b.load ++ admit) ++ binding ++ locals
        snapshotStates ++ b.storage ++ "\n" ++ head ++ " {\n" ++ String.intercalate "\n" run ++ "\n" ++ finish
    return {code, snapshots := snaps, signature := if execute then b.executeSignature else b.runSignature,
            typedHeader := if execute then none else some b.header, emitHeader := !execute}
  let ranges := match site with
    | none => guardHostRanges layout views results (publication.lanes.all (·.carrier == .word))
        module.fixedReads minimum failure
    | some p => p.checks (guardHostRanges layout views ("site" :: results) false
        module.fixedReads minimum failure)
  let guards := values ++ ranges ++ refinements
  let data := site.elim "" fun p => p.storage symbol false ++ "\n"
  let code := snapshotStates ++ data ++ typeDecl ++ definition entry embedded signature ++ " {\n" ++
    String.intercalate "\n" (guards ++ binding ++ descriptors ++ locals) ++ "\n" ++ finish
  let needsHostTypes := !states.isEmpty || outputs.any (·.1.ty.isLoan) || inputs.any fun i => i matches .host .. | .object _ (.slice .bytes)
  let typedHeader := if let some p := site then some (p.header symbol signature)
    else if byValue || needsHostTypes || !objects.isEmpty then
    let hostIncludes := if needsHostTypes then
      let hostTypes := HostView.C.declarations layout.namePrefix layout.hostViews layout.viewABI.cBinding?
      "#include \"vive_core.h\"\n" ++ String.intercalate "\n" hostTypes ++ "\n"
      else ""
    let header := resultIncludes ++ String.join (objects.map (· ++ "\n")) ++ typeDecl ++ hostIncludes ++ cLinkage (signature ++ ";")
    some (if needsHostTypes && !byValue then hostHeaderStart symbol ++ header ++ "#endif\n" else header)
    else none
  let adapts := abi.any (· matches .range .. | .wrapped ..)
  let emitHeader := !embedded && (typedHeader.isSome || adapts)
  let adapter := if adapts then borrowed symbol ret abi embedded form
    else if form == .ordinary then borrowedName symbol embedded else ""
  let typedHeader := if embedded || adapter.isEmpty then typedHeader
    else some (typedHeader.getD (resultIncludes ++ cLinkage (signature ++ ";")) ++ adapter)
  return { code, signature, typedHeader, snapshots := snaps, emitHeader, inlineBorrowed := if embedded then adapter else "",
           valueSignature := if byValue && !embedded then
             some ⟨inputs, publication.fields.map (fun l => (l.name, Object.rustType l.carrier)), rustObjects⟩ else none }

/-- A companion shares the standard admission, invocation and publication
    rules. Only flat address ranges can be reused across calls. -/
def companion (form : Form) (m : Module) (proc : CheckedProc) (symbol : String)
    (protectCancellation : Bool) (invalidInputs : List String) : Result (String × String) := do
  if proc.decl.args.any (fun s => (s.ty matches .owner | .host _) ||
      (form == .site && s.ty == .slice .bytes)) then
    let reason := if form == .site then "a call site requires flat borrowed inputs"
      else "a bound call cannot retain a copied owner or host view"
    throw s!"{symbol}: {reason}"
  let w ← exportWrapper m proc symbol protectCancellation false false
    (invalidInputs := invalidInputs) (form := form)
  return (w.code, w.publicHeader)

end HostABI

def exportHeader (ieee : Bool) : String :=
  "#include \"vive_core.h\"\n#include <string.h>" ++ (if ieee then "\n#include \"ieee.h\"" else "")

/-- Names used by the arithmetic support header and its generated libm calls. -/
def fpRuntimeSymbol (name : String) : Bool :=
  name.startsWith "vv_ieee_" || IEEE.mathRuntimeSymbol name

end Vive.Core.Native
