import Vive.Analysis.Membership
import Vive.Core.HostEntry
import Vive.C.Word
import Vive.Core.Requirements.Structural
import Vive.Identifier
import Vive.Core.OwnerHeaders.Effects
import Vive.Core.ByteLayout
import Vive.Core.CLayout.Types
import Vive.Core.Native.HostABI.Arguments
import Vive.Core.Native.HostABI.Ranges
import Vive.Core.Native.Module
import Vive.Core.Native.Object
import Vive.Core.Native.Target
import Vive.Core.Optimize.LoadRunPlan
import Vive.Core.ScalarInputs

/-! Host signatures, argument checks and result publication for native value exports. -/
namespace Vive.Core.Native.HostABI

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

private def definition (entry : Proc) (embedded : Bool) (signature : String) : String :=
  -- A separately linked worker owns dispatch in its own translation unit.
  if embedded || (entry.nativeLeaf matches some (.linked _)) then signature else specialize signature

/-- Admission and storage shared by an entry and its prepared companions. -/
structure FrameOptions where
  protectCancellation : Bool
  invalidInputs : List String := []
  reborrow : List Nat := []
  sharedFrame : Bool := false
  storageDeclared : Bool := false

structure WrapperOptions extends FrameOptions where
  form : Form := .ordinary
  embedded : Bool := false
  byValue : Bool := false
  workspace : Bool := false
  cleanupFP : Bool := false

structure Wrapper extends Interface where
  code : String
  typeExtents : List TypeExtent := []
  prototype? : Option Prototype := none
  inlineBorrowed : String := ""
  snapshots : List Ty := []

/-- Bank setup and its optional leading argument must agree on every entry. -/
def bankFrame (banked : Bool) (n : Nat) : List String × List String :=
  if !banked then ([],[]) else
  let banks := if n == 0 then "NULL" else "(struct vive_row *[]){" ++
    String.intercalate ", " ((List.range n).map fun i => s!"&rows[{i}]") ++ "}"
  ([s!"  struct vive_row rows[{max 1 n}];",s!"  vive_init(rows, {n});"], [banks])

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
    (options : WrapperOptions) (mayFault ieee : Bool) (frames : Frames) : Result Wrapper := do
  let workspace := options.workspace
  let embedded := options.embedded
  let banked := frames.banked entry.name
  if options.byValue then throw "copied-buffer exports publish one word through a result pointer"
  entry.checkHostEntry (entry.args.take 2)
  let owner :: result :: scratch := entry.args | throw "buffer export needs an owner and a vacant word result"
  unless entry.params.isEmpty && owner.live && owner.ty == .owner && !result.live && result.ty == .word &&
    scratch.all (!·.live) do throw "buffer export needs an owner, a vacant word and vacant scratch"
  for ok in [true,false] do
    unless entry.liveOnExit ok owner && entry.liveOnExit ok result && scratch.all (!entry.liveOnExit ok ·) do
      throw "both exits of a buffer export must return its owner and result with vacant scratch"
  let args := entry.args.zipIdx
  let (bankInit, bankArgs) := bankFrame banked args.length
  let actuals := bankArgs ++ args.map (fun (_,i) => s!"&x{i}")
  let invoke := target ++ "(" ++ String.intercalate ", " actuals ++ ")"
  let dispose := if banked then frames.dispose entry.name "rows" 0 args.length else []
  let finish := copiedFinish invoke options.protectCancellation mayFault banked workspace dispose
  let lines := ["  if (!result || (count && !data)) return false;"] ++
    (if ieee then ["  if (!vv_ieee_admitted()) return false;"] else []) ++ bankInit ++
    args.map (fun (s,i) => "  " ++ layout.ctype s.ty ++ s!" x{i};")
  let base : List Parameter := [.pointer "const uint64_t *" "data", .single "size_t " "count", .pointer "uint64_t *" "result"]
  let api : Prototype := ⟨symbol, "bool", if workspace then .pointer "vv_word_workspace *" "workspace" :: base else base⟩
  let signature := api.declare embedded
  let typedHeader := if workspace then
    some (hostHeaderStart symbol ++ hostInclude ++ "\n" ++ cLinkage (signature ++ ";") ++ "#endif\n") else none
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

/-- All host entries place the bank before the worker's formal parameters.
    The checked input plan determines which arguments travel by value. -/
@[inline] def workerInvocation (m : Module) (name : String) (bankArgs : List String)
    (formals : List α) (index : α → Nat) (actual : α → Bool → String) : String :=
  let slots := Analysis.withMembers formals.length (m.inputs.getD name []) fun byValue =>
    formals.map fun a => actual a (byValue (index a))
  m.symbol name ++ "(" ++ String.intercalate ", " (bankArgs ++ slots) ++ ")"

def workerCall (m : Module) (name : String) (formals : List (Slot × Nat))
    (bankArgs : List String) (prepared := false) (loans : Std.HashSet String := {}) : String :=
  workerInvocation m name bankArgs formals Prod.snd fun (s, i) byValue =>
    if isState s.ty then stateArgument s.ty i byValue
    else if (Snapshot.type? m.layout s).isSome then Snapshot.argument i s byValue
    else
      let arg := s!"x{i}"
      let bound := prepared && s.live && hasDescriptor s.ty && !loans.contains arg
      let place := if bound then "frame->" ++ arg else arg
      if Object.edited s || byValue then place else "&" ++ place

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

private structure Activation where
  prepare : List String
  locals : List String
  finish : String

/-- A forwarding entry checks its frame without invoking a worker. The
    direct entry and its inline projection share this setup and publication. -/
private def activation (module : Module) (entry : Proc) (options : WrapperOptions)
    (publication : Publication) (host : Arguments) (state : StateBinding) : Activation :=
  let banked := module.frames.banked entry.name
  let mayFault := module.faulty.contains entry.name
  let args := entry.args.zipIdx
  let (bankInit,bankArgs) := bankFrame banked entry.args.length
  let invocation := workerCall module entry.name args bankArgs options.form.prepared host.loans
  let status := Publication.Status.of mayFault (!state.retire.isEmpty)
  let locals := args.flatMap fun (s,i) => Snapshot.localArg module.layout host.owned s i
  let dispose := if banked then module.frames.dispose entry.name "rows" 0 entry.args.length else []
  -- A disposer has no caller to handle a preflight refusal. Run it in
  -- the required mode and restore controls before reenabling cancellation.
  let enter := if options.cleanupFP then
      ["  vv_ieee_control prior_fp = vv_ieee_save();"] ++
      (if module.entryFP then ["  vv_ieee_restore(vv_ieee_defaults(prior_fp));"] else []) ++ state.take
    else state.take
  let retire := state.retire ++ dispose
  let leave := if options.cleanupFP then retire ++ ["  vv_ieee_restore(prior_fp);"] else retire
  let finish := publication.finish status invocation options.protectCancellation banked leave enter
  let binding := state.prepare ++ bankInit
  ⟨binding,locals,finish⟩

/-- Emit the host checks and publish the results after a successful call. -/
def exportWrapper (module : Module) (proc : CheckedProc) (symbol : String)
    (options : WrapperOptions) : Result Wrapper := do
  let {toFrameOptions, form, embedded, byValue, workspace, cleanupFP} := options
  let {protectCancellation, invalidInputs, reborrow, sharedFrame, storageDeclared} := toFrameOptions
  let layout := module.layout
  let entry := proc.decl
  let copied := entry.args.head?.any fun s => s.live && s.ty == .owner
  checkEdits module proc
  checkSymbol symbol (module.frames.banked entry.name || copied)
  if copied then
    let target := module.symbol entry.name
    let mayFault := module.faulty.contains entry.name
    if workspace && (mayFault || !OwnerHeaders.fixed proc 0) then
      throw "workspace input requires a stable owner header and ordinary exits"
    return ← copiedBuffer layout entry symbol target options mayFault module.entryFP module.frames
  if workspace then throw "workspace export requires a copied owner input"
  let outputs ← entry.hostSuccessResults true
  let publication := Publication.ofSlots symbol byValue outputs
  let host ← Arguments.prepare module.graph layout entry publication form reborrow
  let snapshotStates := host.snapshotStates layout

  -- Dispatch validates the frame. Execution masks cancellation through publication.
  let dispatch := form == .bound .dispatch
  let execute := form == .bound .execute
  let part := if dispatch || sharedFrame then BoundPart.dispatch else if execute then .execute else .whole
  let state := frameBinding module entry part
  let invoke := fun (_ : Unit) => activation module entry options publication host state
  let results := publication.pointers.map (·.name)
  let minimum := if module.fixedReads then LoadRuns.entryMinimum? proc else none
  let abi := host.parameters ++ host.destinations
  let failure := publication.decline
  let values := (invalidInputs.map fun test => "  if (" ++ test ++ ") return " ++ failure ++ ";") ++
    (if module.entryFP && !cleanupFP then ["  if (!vv_ieee_admitted()) return " ++ failure ++ ";"] else [])
  let frame := fun (_ : Unit) =>
    let slots := entry.args.toArray
    BoundFrame.ofParams symbol abi (fun i => layout.ctype slots[i]!.ty) host.loans
  if form.prepared then
    let b := frame ()
    let bind := if execute then "" else
      let ranges := bindRanges layout host.owned host.views results module.fixedReads minimum b.sameAddresses
      let prepare := ranges ++ host.descriptors layout false ++ b.save ++
        ["  frame->owner = (uintptr_t)frame;", "  return true;"]
      b.bindSignature ++ " {\n" ++ String.intercalate "\n" prepare ++ "\n}\n"
    let admit := values ++ host.refinements
    let code := if dispatch then
        let run := b.live ++ b.load host.dispatchInputs.contains ++ admit ++ state.prepare
        snapshotStates ++ (if sharedFrame then "" else b.declaration storageDeclared) ++ bind ++ b.runSignature ++
          " {\n" ++ String.intercalate "\n" run ++ "\n" ++ b.forward
      else
        let active := invoke ()
        let current := host.descriptors layout true
        let head := if execute then definition entry false b.executeSignature
                    else bind ++ definition entry false b.runSignature
        let run := (if execute then b.load else b.live ++ b.load ++ admit) ++ current ++ active.prepare ++ active.locals
        snapshotStates ++ b.declareStorage storageDeclared ++ head ++ " {\n" ++ String.intercalate "\n" run ++ "\n" ++ active.finish
    return {code, snapshots := host.snapshots, signature := if execute then b.executeSignature else b.runSignature,
            typedHeader := if execute then none else some (b.header protectCancellation), emitHeader := !execute}
  let ret := publication.resultType.getD "bool"
  let site := if form == .site then some (CallSite.plan host.owned host.views results (minimum.map (·.source))) else none
  let symbolName := if form == .site then "vv_site_" ++ symbol else symbol
  let params := if site.isSome then Parameter.pointer ("struct " ++ CallSite.name symbol ++ " *") "site" :: abi else abi
  let api : Prototype := ⟨symbolName, ret, params⟩
  let signature := api.declare embedded
  let typeDecl := if byValue then
    resultType symbol (publication.fields.map fun l => "  " ++ layout.ctype l.carrier ++ " " ++ l.name ++ ";")
    else ""
  let descriptors := host.descriptors layout false
  let ranges := match site with
    | none => guardHostRanges layout host.owned host.views results (publication.lanes.all (·.carrier == .word))
        module.fixedReads minimum failure
    | some p => p.checks (guardHostRanges layout host.owned host.views ("site" :: results) false
        module.fixedReads minimum failure)
  let admit := fun ranges => values ++ ranges ++ host.refinements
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
  let run := fun (active : Activation) start ranges =>
    start ++ String.intercalate "\n" (admit ranges ++ early ++ active.prepare ++ descriptors ++ active.locals) ++ "\n" ++ active.finish
  let data := site.elim "" fun p => p.storage symbol ++ "\n"
  let head := data ++ typeDecl ++ definition entry embedded signature ++ " {\n"
  let project := form == .ordinary && !byValue && !outputs.isEmpty &&
    outputs.all (fun (s,_) => s.ty.isLoan || layout.isPublicObject s.ty)
  let projectionRanges := if embedded && project then
    some (guardHostRanges layout host.owned host.views [] false module.fixedReads minimum failure)
    else none
  let (code,localRun) := if sharedFrame then
      let b := frame ()
      let decl := if form == .ordinary then b.declaration storageDeclared else ""
      let forward := snapshotStates ++ decl ++ head ++
        String.intercalate "\n" (admit ranges ++ state.prepare ++ descriptors ++ b.temporary) ++ "\n" ++ b.forward
      (forward, projectionRanges.map fun rs => run (invoke ()) "" rs)
    else
      let active := invoke ()
      (run active (snapshotStates ++ head) ranges, projectionRanges.map (run active ""))
  let (typedHeader,typeExtents) := Id.run do
    if let some p := site then return (some (p.header symbol signature protectCancellation),[])
    unless byValue || host.needsHostTypes || !host.objects.isEmpty do return (none,[])
    let hostIncludes := if host.needsHostTypes then
      let hostTypes := HostView.C.declarations layout.namePrefix layout.hostViews layout.viewABI.cBinding?
      hostInclude ++ "\n" ++ String.intercalate "\n" hostTypes ++ "\n"
      else ""
    -- Public types carry their own guards. An earlier declaration of this
    -- entry must not hide a type needed by another entry in the package.
    let api := typeDecl ++ hostIncludes ++ cLinkage (signature ++ ";")
    let api := if host.needsHostTypes && !byValue then hostHeaderStart symbol ++ api ++ "#endif\n" else api
    let header := resultIncludes ++ String.join (host.objects.map (·.text ++ "\n")) ++ api
    return (some header,Object.Declaration.extents host.objects resultIncludes.utf8ByteSize)
  let adapts := abi.any (· matches .range .. | .wrapped .. | .reader ..)
  let emitHeader := !embedded && (typedHeader.isSome || adapts)
  let adapter := if adapts then borrowed symbol ret abi embedded form
    else if form == .ordinary then borrowedName symbol embedded else ""
  let adapter := if project then
    let widths := host.inputs.map fun arg => match arg with
      | .object _ ty => floatWidth ty
      | _ => 0
    adapter ++ projection symbol host.parameters host.destinations localRun widths
      (publication.pointers.map fun lane => floatWidth lane.carrier)
    else adapter
  let typedHeader := if embedded || adapter.isEmpty then typedHeader
    else some (typedHeader.getD (resultIncludes ++ cLinkage (signature ++ ";")) ++ adapter)
  return { code, signature, prototype? := some api, typedHeader, typeExtents, snapshots := host.snapshots, emitHeader, inlineBorrowed := if embedded then adapter else "",
           valueSignature := if byValue && !embedded then
             some ⟨host.inputs, publication.fields.map (fun l => (l.name, Object.rustType l.carrier)), host.rustObjects⟩ else none }

/-- A companion shares the standard admission, invocation and publication
    rules. Only flat address ranges can be reused across calls. -/
def companion (form : Form) (m : Module) (proc : CheckedProc) (symbol : String)
    (options : FrameOptions) : Result (String × String) := do
  if proc.decl.args.any (fun s => (s.ty matches .owner | .host _) ||
      (form == .site && s.ty == .slice .bytes)) then
    let reason := if form == .site then "a call site requires flat borrowed inputs"
      else "a bound call cannot retain a copied owner or host view"
    throw s!"{symbol}: {reason}"
  let w ← exportWrapper m proc symbol {toFrameOptions := options, form}
  return (w.code, w.publicHeader)

end Vive.Core.Native.HostABI
