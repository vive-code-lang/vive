import Vive.Core.HostEntry
import Vive.C.Word
import Vive.Core.Requirements.Structural
import Vive.Identifier
import Vive.Core.OwnerHeaders.Effects
import Vive.Core.ByteLayout
import Vive.Core.CLayout.Types
import Vive.Core.Native.HostABI.Ranges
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

/-- Only caller storage can back a result. Return the input windows
    whose C++ adapters must also refuse a temporary owning container. -/
private def checkLenders (records : List Record) (d : Proc) (byValue : Bool)
    (owned : Std.HashSet Ty) : Result (Std.HashSet Nat) := do
  let loans := d.args.filter fun s => !s.live && s.ty.isLoan
  if loans.isEmpty then return {}
  let live := Std.HashSet.ofList d.yes
  let lenders := Std.HashMap.ofList <| d.args.zipIdx.filterMap fun (s,i) =>
    if s.live && live.contains s.name then some (s.name, (s,i)) else none
  let mut windows : Std.HashSet Nat := {}
  for s in loans do
    if byValue || isState s.ty || s.ty == .slice .bytes then
      throw "a native loan result needs the status ABI and a C object element"
    if let .view _ elem := s.ty then
      unless (← ObjectShape.allBitsValid records elem) do
        throw s!"borrowed result '{s.name}' requires unrestricted elements"
    let missing := s!"borrowed result '{s.name}' needs a retained host lender"
    if s.roots.isEmpty then throw missing
    for root in s.roots do
      let some (parent,i) := lenders[root]? | throw missing
      if s.ty.isWindow then
        if parent.ty.isWindow then windows := windows.insert i
        else unless Object.edited parent && owned.contains parent.ty && (parent.ty matches .named ..) do throw missing
      else if parent.ty matches .slice _ then windows := windows.insert i
      else unless parent.ty matches .ref _ | .slots _ | .buf _ do throw missing
  return windows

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
  else if s.ty.isByteView then some (.bytes i s.ty.isExclusiveView)
  else if isState s.ty then some (.object i s.ty)
  else if let some (ty, writable) := Object.address? s then some (.address i ty writable)
  else some (.object i s.ty)

private def Input.parameter (layout : Layout) (hidden owned : Std.HashSet Ty) (windows : Std.HashSet Nat) : Input → Parameter
  | .boolean i => .single "bool " s!"x{i}"
  | .host i (.record name) => .single (layout.ctype (.host (.record name))) s!"x{i}"
  | .host i .text => .range "const uint8_t" i true
  | .host i (.slice elem) =>
    .range ("const " ++ HostView.C.elementType layout.namePrefix elem layout.viewABI.cBinding?) i
  | .address i e w =>
    if !layout.isPublicObject e then Snapshot.parameter e (owned.contains e) (!w) s!"x{i}"
    else .pointer ((if w then "" else "const ") ++ layout.ctype e ++ " *") s!"x{i}"
  | .object i (.view w e) => .range ((if w then "" else "const ") ++ layout.ctype e) i false (windows.contains i)
  | .object i (.slice e) => .range ("const " ++ layout.ctype e) i false (windows.contains i)
  | .object i ty =>
    if isState ty then stateParameter hidden ty i
    else if owned.contains ty then
      .consumed (Snapshot.carrier ty true ++ " *") ("vv_val_" ++ Snapshot.label ty) s!"x{i}"
    else .single (layout.ctype ty ++ " ") s!"x{i}"
  | .span i => .range "const uint64_t" i
  | .bytes i w => .range (if w then "uint8_t" else "const uint8_t") i true (windows.contains i)

private def Lane.window (layout : Layout) (lane : Lane) (elem : Ty) : Parameter :=
  let name := if lane.carrier.isExclusiveView then "mutview" else "view"
  .wrapped (layout.ctype lane.carrier ++ " *") s!"::vive::borrowed::{name}<{layout.ctype elem}>" lane.name

private def Lane.parameter (layout : Layout) (owned : Std.HashSet Ty) (lane : Lane) : Parameter :=
  match lane.carrier with
  | .view _ elem => lane.window layout elem
  | .bytes | .mutbytes | .packedBytes .. => lane.window layout .octet
  | .slice elem => .wrapped "vv_slice *" s!"::vive::borrowed::slice<{layout.ctype elem}>" lane.name
  | .ref elem =>
    if owned.contains elem then
      .wrapped (Snapshot.reader elem ++ " *") ("vv_ref_" ++ Snapshot.label elem) lane.name
    else .pointer s!"const {layout.ctype elem} **" lane.name
  | ty =>
    if layout.isPublicObject ty then .pointer (layout.ctype ty ++ " *") lane.name
    else Snapshot.parameter ty (owned.contains ty) false lane.name

structure ValueSignature where
  inputs : List Input
  fields : List (String × String)
  objects : List String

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

private def CallSite.plan (owned : Std.HashSet Ty) (views : List (Slot × Nat)) (results : List String)
    (minimum : Option Nat) : CallSite := Id.run do
  let mut site := ({} : CallSite).add "site"
  for (s,i) in views do
    if Snapshot.reads owned s then
      site := (site.add s!"x{i}.value").add s!"x{i}.domain"
    else if (Object.address? s).isSome || Snapshot.hasValueInput s || isState s.ty then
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

private def CallSite.storage (p : CallSite) (symbol : String) :=
  frameStorage (CallSite.name symbol) s!"uintptr_t ranges[{p.words}];"

private def CallSite.header (p : CallSite) (symbol signature : String) (protectCancellation : Bool) :=
  String.intercalate "\n" [
    s!"#ifndef VV_CALL_SITE_{symbol}",
    s!"#define VV_CALL_SITE_{symbol}", p.storage symbol, cLinkage (signature ++ ";"),
    "#ifdef __cplusplus", "extern \"C++\" { namespace vive {",
    "#ifndef VV_CALL_SITE_DECLARED", "#define VV_CALL_SITE_DECLARED",
    "template<auto Entry, class = decltype(Entry)> class call_site;", "#endif",
    frameImports [CallSite.name symbol, "vv_site_" ++ symbol],
    "template<class... Args> class call_site<&" ++ symbol ++ ", bool (*)(Args...)> {",
    "    detail::" ++ CallSite.name symbol ++ " ranges_{};",
    "public:",
    "    bool operator()(Args... args)" ++ noexceptFor protectCancellation ++ " {",
    s!"        return detail::vv_site_{symbol}(&ranges_, args...);",
    "    }", "};", "} }", "#endif", "#endif", ""]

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
  typeExtents : List TypeExtent := []
  prototype? : Option Prototype := none
  inlineBorrowed : String := ""
  snapshots : List Ty := []

private def resultTypeStart (symbol : String) : String :=
  let guard := "VV_RESULT_TYPE_" ++ symbol
  String.intercalate "\n" ["#ifndef " ++ guard, "#define " ++ guard, "struct " ++ symbol ++ "_result {", "  bool ok;", ""]

def resultType (symbol : String) (fields : List String) :=
  resultTypeStart symbol ++ String.intercalate "\n" (fields ++ ["};", "#endif", ""])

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
  let base : List Parameter := [.pointer "const uint64_t *" "data", .single "size_t " "count", .pointer "uint64_t *" "result"]
  let api : Prototype := ⟨symbol, "bool", if workspace then .pointer "vv_word_workspace *" "workspace" :: base else base⟩
  let signature := api.declare embedded
  let typedHeader := if workspace then
    some (hostHeaderStart symbol ++ "#include \"vive_frame.h\"\n" ++ cLinkage (signature ++ ";") ++ "#endif\n") else none
  return {code := definition entry embedded signature ++ " {\n" ++ String.intercalate "\n" lines ++ "\n" ++ finish ++ "\n}",
          signature, prototype? := some api, typedHeader, emitHeader := !embedded}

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

/-- The linker supplies positions common to the declaration and its worker.
    A table of byte rows also depends on the addresses inside it. -/
private def scopedInputs (entry : Proc) (layout : Layout) (hidden owned : Std.HashSet Ty)
    (indices : List Nat) : Result (Std.HashSet String) := do
  -- A binding can remember a carrier address, but each handoff is a new call.
  let mut loans := Std.HashSet.ofList (entry.args.zipIdx.filterMap fun (s,i) =>
    if Snapshot.take layout s then some s!"x{i}" else none)
  if indices.isEmpty then return loans
  let slots := entry.args.toArray
  for i in indices do
    let some slot := slots[i]? | throw s!"unknown reborrow position {i}"
    let some input := hostInput? slot i | throw s!"cannot reborrow output '{slot.name}'"
    let arg := input.parameter layout hidden owned {}
    if (arg matches .single ..) || slot.ty == .slice .bytes then
      throw s!"reborrow position {i} requires a flat borrowed input"
    loans := loans.insert arg.field
  return loans

def workerCall (m : Module) (name : String) (formals : List (Slot × Nat))
    (banks : String) (prepared := false) (loans : Std.HashSet String := {}) : String :=
  let values := Std.HashSet.ofList (m.inputs.getD name [])
  let slots := formals.map fun (s, i) =>
    if isState s.ty then stateArgument s.ty i (values.contains i)
    else if (Snapshot.type? m.layout s).isSome then Snapshot.argument i s (values.contains i)
    else
      let arg := s!"x{i}"
      let bound := prepared && s.live && hasDescriptor s.ty && !loans.contains arg
      let place := if bound then "frame->" ++ arg else arg
      if Object.edited s || values.contains i then place else "&" ++ place
  let args := (if m.frames.banked name then [banks] else []) ++ slots
  m.symbol name ++ "(" ++ String.intercalate ", " args ++ ")"

/-- Admission precedes every handoff. A taken carrier lends its storage
    to the worker and recovers its disposer only on a live return. -/
def frameBinding (m : Module) (entry : Proc) (part := BoundPart.whole) : StateBinding :=
  let fault := m.faulty.contains entry.name
  let retired := if fault && part != .dispatch then entry.args.zipIdx.filterMap fun (s,i) => do
    guard (Object.edited s)
    let t ← Snapshot.type? m.layout s
    let field := if Foreign.admitsSnapshot m.graph.records t then "ready = 0" else "drop = NULL"
    return s!"    x{i}->{field};"
  else []
  let state := stateBinding m.layout (stateSlots entry) (m.inputs.getD entry.name []) fault part retired.toArray
  let taking := if part == .dispatch then [] else entry.args.zipIdx.filter fun (s,_) => Snapshot.take m.layout s
  let take := taking.map fun (_,i) => s!"  x{i}->drop = NULL;"
  -- A split worker can have a local copy of the destructor. Keep the
  -- exact function pointer that the public entry checked.
  let retained := taking.filterMap fun (s,i) =>
    (Snapshot.restore entry s fault).map fun test => (s.ty, i, test)
  let save := retained.map fun (t,i,_) => s!"  void (*drop{i})({m.layout.ctype t} *) = x{i}->drop;"
  let restore := retained.map fun (_,i,test) => s!"  if ({test}) x{i}->drop = drop{i};"
  let retire := state.retire ++ restore
  let status := if fault && !retire.isEmpty then ["  int state_status;"] else []
  { prepare := status ++ state.prepare ++ save, take, retire }

/-- Emit the host checks and publish the results after a successful call. -/
def exportWrapper (module : Module) (proc : CheckedProc) (symbol : String)
    (protectCancellation embedded byValue : Bool) (workspace := false)
    (invalidInputs : List String := []) (form : Form := .ordinary) (reborrow : List Nat := [])
    (sharedFrame storageDeclared := false) (cleanupFP := false) : Result Wrapper := do
  let layout := module.layout
  let target := module.symbol proc.decl.name
  let mayFault := module.faulty.contains proc.decl.name
  let banked := module.frames.banked proc.decl.name
  let entry := proc.decl
  checkEdits module proc
  checkSymbol symbol (banked || entry.args.head?.any fun s => s.live && s.ty == .owner)
  if entry.args.head?.any (fun s => s.live && s.ty == .owner) then
    if workspace && (mayFault || !OwnerHeaders.fixed proc 0) then
      throw "workspace input requires a stable owner header and ordinary exits"
    return ← copiedBuffer layout entry symbol target protectCancellation mayFault module.entryFP embedded byValue workspace module.frames
  if workspace then throw "workspace export requires a copied owner input"
  let outputs ← entry.hostSuccessResults true
  let states := stateSlots entry
  for (s,_) in states do checkState module.graph entry s byValue
  let args := entry.args.zipIdx
  let publication := Publication.ofSlots symbol byValue outputs
  let residents := states.filterMap fun (s,_) => match s.ty.referent with
    | .buf elem => some elem
    | _ => none
  let opaqueElems := residents.eraseDups.filter (!ObjectShape.plainElement module.graph.records ·)
  let hidden := Std.HashSet.ofList (opaqueElems.map Ty.buf)
  let exposed := if hidden.isEmpty then args else args.filter fun (s,_) => !hidden.contains s.ty.referent
  let snaps := (exposed.filterMap fun (s,_) => Snapshot.type? layout s).eraseDups
  let owned := Std.HashSet.ofList (snaps.filter (!Foreign.admitsSnapshot module.graph.records ·))
  let windows ← checkLenders module.graph.records entry byValue owned
  let snapshotStates := String.join (snaps.map fun t => Snapshot.state layout t (owned.contains t))
  let (objects,rustObjects) ← Snapshot.objects module.graph layout entry owned byValue snaps exposed
  let objects := objects ++ (opaqueDeclarations opaqueElems).map fun text => { text }
  let inputs := args.filterMap fun (s,i) => hostInput? s i
  let views := args.filter fun (s,_) =>
    s.live && (s.ty.isMemoryView || s.ty.isHostBorrow || Object.isView s.ty || Object.edited s ||
      owned.contains s.ty || isState s.ty)
  let loans ← scopedInputs entry layout hidden owned reborrow
  let describe := fun (s : Slot) (i : Nat) => Id.run do
    if let .view w _ := s.ty then
      let ty := if w then "uint8_t" else "const uint8_t"
      return some ("  " ++ layout.ctype s.ty ++ s!" x{i} = " ++ "{ " ++ s!"({ty} *)p{i}, n{i}" ++ " };")
    unless hasDescriptor s.ty do return none
    let n := toString i
    return some ("  " ++ layout.ctype s.ty ++ " x" ++ n ++ " = { p" ++ n ++ ", n" ++ n ++ " };")
  let descriptors := views.filterMap fun (s,i) => if loans.contains s!"x{i}" then none else describe s i
  let (bankInit,banks) := bankFrame args.length
  -- Dispatch validates the frame. Execution masks cancellation through publication.
  let dispatch := form == .bound .dispatch
  let execute := form == .bound .execute
  let part := if dispatch || sharedFrame then BoundPart.dispatch else if execute then .execute else .whole
  let invocation := workerCall module entry.name args banks form.prepared loans
  let state := frameBinding module entry part
  let status := Publication.Status.of mayFault (!state.retire.isEmpty)
  let locals := args.flatMap fun (s,i) => Snapshot.localArg layout owned s i
  let ret := publication.resultType.getD "bool"
  let results := publication.pointers.map (·.name)
  let minimum := if module.fixedReads then LoadRuns.entryMinimum? proc else none
  let site := if form == .site then some (CallSite.plan owned views results (minimum.map (·.source))) else none
  let symbolName := if form == .site then "vv_site_" ++ symbol else symbol
  let parameters := inputs.map (Input.parameter layout hidden owned windows)
  let destinations := publication.pointers.map (Lane.parameter layout owned)
  let abi := parameters ++ destinations
  let params := if site.isSome then Parameter.pointer ("struct " ++ CallSite.name symbol ++ " *") "site" :: abi else abi
  let api : Prototype := ⟨symbolName, ret, params⟩
  let signature := api.declare embedded
  let typeDecl := if byValue then
    resultType symbol (publication.fields.map fun l => "  " ++ layout.ctype l.carrier ++ " " ++ l.name ++ ";")
    else ""
  let failure := publication.decline
  let dispose := if banked then module.frames.dispose entry.name "rows" 0 args.length else []
  -- A disposer has no caller to handle a preflight refusal. Run it in
  -- the required mode and restore controls before reenabling cancellation.
  let enter := if cleanupFP then
      ["  vv_ieee_control prior_fp = vv_ieee_save();"] ++
      (if module.entryFP then ["  vv_ieee_restore(vv_ieee_defaults(prior_fp));"] else []) ++ state.take
    else state.take
  let retire := state.retire ++ dispose
  let leave := if cleanupFP then retire ++ ["  vv_ieee_restore(prior_fp);"] else retire
  let finish := publication.finish status invocation protectCancellation banked leave enter
  let checksBySlot ← args.mapM fun (s,i) => do
    if isState s.ty then return []
    if s.live then
      if let some t := Snapshot.type? layout s then
        if Snapshot.reads owned s then
          return [s!"  if ({Snapshot.wrongDomain layout t s!"x{i}"}) return {failure};"]
        if owned.contains t then return [s!"  if (x{i}->drop != {layout.dropName t}) return {failure};"]
        return Snapshot.inputChecks layout module.graph t i failure
    let checks ← Object.inputChecks layout module.graph s i failure
    if form.prepared && !checks.isEmpty && !loans.contains s!"x{i}" then
      if let .slice elem := s.ty then
        let ty := layout.ctype elem
        return [s!"  const {ty} *p{i} = (const {ty} *)frame->x{i}.data;",
                s!"  size_t n{i} = frame->x{i}.len;"] ++ checks
    return checks
  let vacancies := publication.pointers.filterMap fun lane =>
    if owned.contains lane.carrier then some s!"  if ({lane.name}->drop) return {failure};" else none
  let refinements := checksBySlot.flatten ++ vacancies
  let values := (invalidInputs.map fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";") ++
    (if module.entryFP && !cleanupFP then ["  if (!vv_ieee_admitted()) return " ++ failure ++ ";"] else [])
  let binding := state.prepare ++ (if banked then bankInit else [])
  let frame := fun (_ : Unit) =>
    let slots := entry.args.toArray
    BoundFrame.ofParams symbol abi (fun i => layout.ctype slots[i]!.ty) loans
  if form.prepared then
    let b := frame ()
    let ranges := bindRanges layout owned views results module.fixedReads minimum b.sameAddresses
    let prepare := ranges ++ descriptors ++ b.save ++
      ["  frame->owner = (uintptr_t)frame;", "  return true;"]
    let bind := b.bindSignature ++ " {\n" ++ String.intercalate "\n" prepare ++ "\n}\n"
    let current := views.filterMap fun (s,i) => if loans.contains s!"x{i}" then describe s i else none
    let admit := values ++ refinements
    let code := if dispatch then
        let used := Std.HashSet.ofList <| (args.zip checksBySlot).filterMap fun ((s,i),checks) =>
          if isState s.ty || !checks.isEmpty then some s!"x{i}" else none
        let run := b.live ++ b.load used.contains ++ admit ++ state.prepare
        snapshotStates ++ (if sharedFrame then "" else b.declaration storageDeclared) ++ bind ++ b.runSignature ++
          " {\n" ++ String.intercalate "\n" run ++ "\n" ++ b.forward
      else
        let head := if execute then definition entry false b.executeSignature
                    else bind ++ definition entry false b.runSignature
        let run := (if execute then b.load else b.live ++ b.load ++ admit) ++ current ++ binding ++ locals
        snapshotStates ++ b.declareStorage storageDeclared ++ head ++ " {\n" ++ String.intercalate "\n" run ++ "\n" ++ finish
    return {code, snapshots := snaps, signature := if execute then b.executeSignature else b.runSignature,
            typedHeader := if execute then none else some (b.header protectCancellation), emitHeader := !execute}
  let ranges := match site with
    | none => guardHostRanges layout owned views results (publication.lanes.all (·.carrier == .word))
        module.fixedReads minimum failure
    | some p => p.checks (guardHostRanges layout owned views ("site" :: results) false
        module.fixedReads minimum failure)
  let admit := fun ranges => values ++ ranges ++ refinements
  -- Finish host admission before testing the effect-free edge. No resource
  -- or output crosses it, so cancellation can stay in the caller's state.
  let early := if protectCancellation && publication.lanes.isEmpty && !byValue &&
      module.debugInfo.isNone && form == .ordinary then
    ((module.effects.summary entry.name).earlySuccess?).toList.map fun e =>
      let word := C.word fun i => s!"x{i}"
      let test := C.compare e.op (word e.left) (word e.right)
      let test := if e.whenTrue then test else "!(" ++ test ++ ")"
      s!"  if ({test}) return true;"
    else []
  let run := fun start ranges =>
    start ++ String.intercalate "\n" (admit ranges ++ early ++ binding ++ descriptors ++ locals) ++ "\n" ++ finish
  let data := site.elim "" fun p => p.storage symbol ++ "\n"
  let head := data ++ typeDecl ++ definition entry embedded signature ++ " {\n"
  let code := if sharedFrame then
      let b := frame ()
      let decl := if form == .ordinary then b.declaration storageDeclared else ""
      snapshotStates ++ decl ++ head ++
        String.intercalate "\n" (admit ranges ++ state.prepare ++ descriptors ++ b.temporary) ++ "\n" ++ b.forward
    else run (snapshotStates ++ head) ranges
  let needsHostTypes := !states.isEmpty || outputs.any (·.1.ty.isLoan) || inputs.any fun i => i matches .host .. | .object _ (.slice .bytes)
  let (typedHeader,typeExtents) := Id.run do
    if let some p := site then return (some (p.header symbol signature protectCancellation),[])
    unless byValue || needsHostTypes || !objects.isEmpty do return (none,[])
    let hostIncludes := if needsHostTypes then
      let hostTypes := HostView.C.declarations layout.namePrefix layout.hostViews layout.viewABI.cBinding?
      "#include \"vive_core.h\"\n" ++ String.intercalate "\n" hostTypes ++ "\n"
      else ""
    -- Public types carry their own guards. An earlier declaration of this
    -- entry must not hide a type needed by another entry in the package.
    let api := typeDecl ++ hostIncludes ++ cLinkage (signature ++ ";")
    let api := if needsHostTypes && !byValue then hostHeaderStart symbol ++ api ++ "#endif\n" else api
    let header := resultIncludes ++ String.join (objects.map (·.text ++ "\n")) ++ api
    return (some header,Object.Declaration.extents objects resultIncludes.utf8ByteSize)
  let adapts := abi.any (· matches .range .. | .wrapped .. | .reader ..)
  let emitHeader := !embedded && (typedHeader.isSome || adapts)
  let adapter := if adapts then borrowed symbol ret abi embedded form
    else if form == .ordinary then borrowedName symbol embedded else ""
  let adapter := if form == .ordinary && !byValue && !outputs.isEmpty &&
      outputs.all (fun (s,_) => s.ty.isLoan || layout.isPublicObject s.ty) then
    let localRun := if embedded then
      some (run "" (guardHostRanges layout owned views [] false module.fixedReads minimum failure))
      else none
    let widths := inputs.map fun arg => match arg with
      | .object _ ty => floatWidth ty
      | _ => 0
    adapter ++ projection symbol parameters destinations localRun widths
      (publication.pointers.map fun lane => floatWidth lane.carrier)
    else adapter
  let typedHeader := if embedded || adapter.isEmpty then typedHeader
    else some (typedHeader.getD (resultIncludes ++ cLinkage (signature ++ ";")) ++ adapter)
  return { code, signature, prototype? := some api, typedHeader, typeExtents, snapshots := snaps, emitHeader, inlineBorrowed := if embedded then adapter else "",
           valueSignature := if byValue && !embedded then
             some ⟨inputs, publication.fields.map (fun l => (l.name, Object.rustType l.carrier)), rustObjects⟩ else none }

/-- A companion shares the standard admission, invocation and publication
    rules. Only flat address ranges can be reused across calls. -/
def companion (form : Form) (m : Module) (proc : CheckedProc) (symbol : String)
    (protectCancellation : Bool) (invalidInputs : List String) (reborrow : List Nat := [])
    (sharedFrame storageDeclared := false) : Result (String × String) := do
  if proc.decl.args.any (fun s => (s.ty matches .owner | .host _) ||
      (form == .site && s.ty == .slice .bytes)) then
    let reason := if form == .site then "a call site requires flat borrowed inputs"
      else "a bound call cannot retain a copied owner or host view"
    throw s!"{symbol}: {reason}"
  let w ← exportWrapper m proc symbol protectCancellation false false
    (invalidInputs := invalidInputs) (form := form) (reborrow := reborrow) (sharedFrame := sharedFrame) (storageDeclared := storageDeclared)
  return (w.code, w.publicHeader)

end HostABI

def exportHeader (ieee : Bool) : String :=
  "#include \"vive_core.h\"\n#include <string.h>" ++ (if ieee then "\n#include \"ieee.h\"" else "")

/-- Names used by the arithmetic support header and its generated libm calls. -/
def fpRuntimeSymbol (name : String) : Bool :=
  name.startsWith "vv_ieee_" || IEEE.mathRuntimeSymbol name

end Vive.Core.Native
