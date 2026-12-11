import Vive.Core.IR.ExitMasks
import Vive.Core.Requirements.Structural
import Vive.Identifier
import Vive.Core.ByteRanges.Guards
import Vive.Core.Native
import Vive.Core.HostOwned
import Vive.Core.OutputPlacement
import Vive.JsonOutput

namespace Vive.Core.Native.HostOwning
open HostOwned (EntryStatus)
open JsonOutput (encode)

structure Owner where
  name : String
  ty : Ty
  rustType : Option String

private def Owner.isHost (o : Owner) : Bool := o.rustType.isSome

structure Method where
  owner : String
  name : String
  proc : String
  receiver : String

private partial def movable (p : Checked) (ty : Ty) (active : List Ty := []) : Result Unit :=
  match ty with
  | .word | .owner => pure ()
  | .cell t | .buf t | .slots t => movable p t active
  | t@(.named ..) => do
    if active.contains t then return ()
    if (t.scopedRoots? p.records).isSome then
      throw s!"{t.spelling}: scoped owner requires a live shared view and cannot be exported"
    if (t.hostOwnedBinding p.records).isSome then return ()
    let some params := t.dropParams p.records
      | throw s!"{t.spelling}: no implicit disposer; first owning profile requires closed structural disposal"
    unless params.isEmpty do
      throw s!"{t.spelling}: first profile requires a closed structural disposer"
    for f in ← concreteFields p t do movable p f.ty (t :: active)
  | t => throw s!"{t.spelling}: first profile rejects borrowed, address-dependent, cursor and unresolved storage"

private def ownerFor (p : Checked) (owners : List Owner) (ty : Ty) : Result Owner := do
  let target := match ty with | .ref t => t | _ => ty
  let some owner := owners.find? (·.ty == target) | do
    -- Declared owners passed movable during configuration. Diagnose unsupported
    -- storage before asking for a declaration that could never admit it.
    unless ty.isBorrowed do movable p ty
    throw s!"{target.spelling}: exported ownership type needs one API type declaration"
  return owner

private def parseConfig (p : Checked) (src : String) : Result (List Owner × List Method) := do
  let mut owners := []
  let mut methods := []
  for line in src.splitOn "\n" do
    let words := (((line.splitOn "#").head!).split Char.isWhitespace).filter (· != "")
    match words with
    | [] => pure ()
    | ["type", name, proc, slot] =>
      unless Identifier.valid name do throw "API type must be an ASCII identifier"
      let d := (← p.procedure proc).decl
      let some s := d.args.find? (·.name == slot)
        | throw s!"{d.name}: no formal '{slot}'"
      unless s.ty.owns do throw s!"{name}: API type must own its representation"
      movable p s.ty
      if owners.any (fun o => o.name == name || o.ty == s.ty) then throw "duplicate API owner"
      owners := owners ++ [⟨name,s.ty,(s.ty.hostOwnedBinding p.records).map (·.typeIdentity)⟩]
    | ["method", owner, name, proc, receiver] =>
      unless Identifier.valid name && name != "as_ref" do throw "invalid or reserved API method name"
      if methods.any (fun m => m.owner == owner && m.name == name) then throw "duplicate API method"
      methods := methods ++ [⟨owner,name,proc,receiver⟩]
    | _ => throw "expected: type API_NAME PROCEDURE SLOT | method API_NAME METHOD PROCEDURE RECEIVER_OR_-"
  unless !owners.isEmpty && !methods.isEmpty do throw "expected API types and methods"
  return (owners, methods)

inductive ReceiverMode where
  | shared | edit | move
  deriving BEq

private def ReceiverMode.spelling : ReceiverMode → String
  | .shared => "shared" | .edit => "mut" | .move => "move"

/-- One ABI plan determines both entry heads and the Rust caller construction. -/
inductive ABICaller where
  | wordInput | hostInput | controlInput | sharedHost | sharedControl | sharedBytes
  | wordOutput | hostOutput | controlOutput | loanOutput
  | receiver (mode : ReceiverMode)
  deriving BEq

private def ABICaller.spelling : ABICaller → String
  | .wordInput => "word_input" | .hostInput => "host_input" | .controlInput => "control_input"
  | .sharedHost => "shared_host" | .sharedControl => "shared_control" | .sharedBytes => "shared_bytes"
  | .wordOutput => "word_output" | .hostOutput => "host_output"
  | .controlOutput => "control_output" | .loanOutput => "loan_output"
  | .receiver mode => mode.spelling ++ "_receiver"

structure ABISlot where
  slot : Slot
  index : Nat
  apiType : String
  caller : ABICaller
  ok : Bool
  err : Bool

structure Root where
  method : Method
  program : Checked
  args : List ABISlot
  receiver : Option (Nat × ReceiverMode)

private def admitSlot (p : Checked) (owners : List Owner) (name : String)
    (s : Slot) (i : Nat) (ok err : Bool) : Result ABISlot := do
  let (apiType, caller) ← match s.ty with
    | .word => pure ("u64", if s.live then ABICaller.wordInput else .wordOutput)
    | .bytes => do
      unless s.live && ok && err && s.origins.isNone do
        throw s!"{name}.{s.name}: borrowed bytes must be incoming and remain live on both exits"
      pure ("bytes", .sharedBytes)
    | .ref _ => do
      let o ← ownerFor p owners s.ty
      if s.live then
        unless ok && err && s.origins.isNone do
          throw s!"{name}.{s.name}: incoming reference must remain live"
        pure (o.name, if o.isHost then .sharedHost else .sharedControl)
      else
        unless o.isHost && s.origins.isSome do
          throw s!"{name}.{s.name}: returned loan must refer to a nominal host value"
        pure (o.name, .loanOutput)
    | t => do
      if t.isBorrowed then throw "owning profile supports only read-only owner references and incoming bytes"
      let o ← ownerFor p owners t
      pure (o.name, if o.isHost then (if s.live then .hostInput else .hostOutput)
        else if s.live then .controlInput else .controlOutput)
  return ⟨s, i, apiType, caller, ok, err⟩

private def admit (p : Checked) (owners : List Owner) (method : Method) : Result Root := do
  let some owner := owners.find? (·.name == method.owner) | throw "unknown API owner"
  if owner.isHost then throw "methods belong to generated native owners; Rust T remains its original type"
  let lowered ← lowerKeys p method.proc
  let faulty ← lowered.faultingProcs
  if faulty.contains method.proc then
    throw s!"{method.proc}: reachable post-lowering Fault path (including callees); owning export refused"
  for f in lowered.procs do
    if f.decl.nativeLeaf.isSome then
      throw s!"{method.proc}: reachable foreign leaf '{f.decl.name}' is outside first owning profile"
  let d := (← lowered.procedure method.proc).decl
  unless !d.isPrivate && d.params.isEmpty do throw "owning entry must be public and concrete"
  let args ← d.withExitMasks d.args.length fun ok err =>
    d.args.mapIdxM fun i s => admitSlot p owners d.name s i (ok s.name) (err s.name)
  let receiver ← if method.receiver == "-" then pure none else do
    let some arg := args.find? (·.slot.name == method.receiver)
      | throw s!"{d.name}: no formal '{method.receiver}'"
    unless arg.slot.live do throw "receiver must be live on entry"
    if arg.slot.ty == .ref owner.ty then pure (some (arg.index, ReceiverMode.shared)) else do
      unless arg.slot.ty == owner.ty do throw "receiver type differs from API owner"
      pure (some (arg.index, if arg.ok && arg.err then .edit else .move))
  for arg in args do
    if arg.caller == .loanOutput then
      let some (_, mode) := receiver | throw "returned loan requires a shared receiver"
      unless mode == .shared && arg.slot.exactRoot? == some method.receiver do
        throw "returned loan must derive from the shared receiver"
  return ⟨method, lowered, args, receiver⟩

structure ABIArg extends ABISlot where
  objectType : String
  shared : Bool

private def ABIArg.writeOk (a : ABIArg) : Bool := !a.shared && a.ok
private def ABIArg.writeErr (a : ABIArg) : Bool := !a.shared && a.err

private def ABIArg.parameterType (a : ABIArg) : String :=
  match a.caller with
  | .wordInput | .wordOutput => "uint64_t *"
  | .loanOutput => "const void **"
  | _ => if a.shared then "const void *" else "void *"

private def symbol (stem : String) := "vive_host_" ++ stem
private def typedSymbol (stem : String) := "vive_typed_" ++ stem
private def dropStem (owner : Owner) := "drop_" ++ owner.name

private def planArg (layout : Layout) (root : Root) (a : ABISlot) : ABIArg :=
  let caller := match root.receiver with
    | some (i, mode) => if a.index == i then .receiver mode else a.caller
    | none => a.caller
  let s := a.slot
  let objectTy := match s.ty with | .ref t => if s.live then t else s.ty | t => t
  ⟨{ a with caller }, layout.ctype objectTy, s.ty.isBorrowed && s.live⟩

private def slotJson (arg : ABIArg) : JsonOutput.Value :=
  let s := arg.slot
  let (kind, liveRepresentation) := match arg.caller with
    | .wordInput | .wordOutput => ("word", "valid_scalar")
    | .sharedBytes => ("bytes", "valid_borrowed_bytes_descriptor")
    | .hostInput | .hostOutput => ("host", "valid_host_maybe_padding")
    | .sharedHost | .loanOutput => ("ref", "valid_host_maybe_padding")
    | .sharedControl | .receiver .shared => ("ref", "valid_control_maybe_padding")
    | .controlInput | .controlOutput | .receiver .edit | .receiver .move => ("owner", "valid_control_maybe_padding")
  let representation := if s.live then liveRepresentation else "uninitialized_output"
  JsonOutput.object [
    ("index", encode arg.index), ("name", encode s.name), ("kind", encode kind),
    ("type", encode arg.apiType), ("vive_type", encode s.ty.spelling),
    ("live", encode s.live), ("ok", encode arg.ok),
    ("err", encode arg.err), ("loan_from", encode s.exactRoot?),
    ("abi", JsonOutput.object [("caller", encode arg.caller.spelling),
      ("object_c_type", encode arg.objectType), ("parameter_c_type", encode arg.parameterType),
      ("shared", encode arg.shared), ("write_ok", encode arg.writeOk), ("write_err", encode arg.writeErr),
      ("representation", encode representation)])]

/-- Exactly one body supplies local setup, worker invocation and both writebacks. -/
private def wrapperBody (l : Lowering) (name : String) (args : List ABIArg)
    (direct : ABIArg → Bool := fun _ => false) : String :=
  let layout := l.layout
  let banked := l.frames.banked name
  let (bankInit, bankArgs) := HostABI.bankFrame banked args.length
  let staged := args.filter (!direct ·)
  let locals := staged.map fun arg =>
    let s := arg.slot
    let n := toString arg.index
    match arg.caller with
    | .sharedHost => "  " ++ layout.ctype s.ty ++ " x" ++ n ++ " = p" ++ n ++ ";"
    | .sharedBytes => "  vv_bytes x" ++ n ++ "; memcpy(&x" ++ n ++ ", p" ++ n ++ ", sizeof x" ++ n ++ ");"
    | .sharedControl | .receiver .shared =>
      "  " ++ arg.objectType ++ " r" ++ n ++ "; memcpy(&r" ++ n ++ ", p" ++ n ++ ", sizeof r" ++ n ++ ");\n  " ++
        layout.ctype s.ty ++ " x" ++ n ++ " = &r" ++ n ++ ";"
    | _ => "  " ++ layout.ctype s.ty ++ " x" ++ n ++ ";" ++
        (if s.live then " memcpy(&x" ++ n ++ ", p" ++ n ++ ", sizeof x" ++ n ++ ");" else "")
  let writes := staged.filterMap fun arg =>
    if !arg.writeOk && !arg.writeErr then none else
      let lead := if arg.writeOk && arg.writeErr then "  " else if arg.writeOk then "  if (ok) " else "  if (!ok) "
      let n := toString arg.index
      let write := if arg.caller == .loanOutput then "*p" ++ n ++ " = x" ++ n ++ ";" else
        "memcpy(p" ++ n ++ ", &x" ++ n ++ ", sizeof x" ++ n ++ ");"
      some (lead ++ write)
  let invoke := HostABI.workerInvocation l.toModule name bankArgs args (·.index) fun a byValue =>
    if direct a then "(" ++ a.objectType ++ " *)p" ++ toString a.index
    else (if byValue then "x" else "&x") ++ toString a.index
  let call := "  bool ok = " ++ invoke ++ ";"
  let dispose := if banked then l.frames.dispose name "rows" 0 args.length else []
  let result := s!"  return ok ? {EntryStatus.workerOk.code} : {EntryStatus.workerErr.code};\n"
  String.intercalate "\n" (bankInit ++ locals ++ [call] ++ dispose ++ writes ++ [result])

/-- The worker receives a local receiver snapshot. These operations access
    only worker frames, separate outputs and the receiver's owned slot backing.
    Opaque transfers copy the representation without calling its destructor. -/
private def stagedReceiver (root : Root) (args : List ABIArg) : Option Nat := do
  let (receiver, .edit) ← root.receiver | none
  guard <| args.all fun a => match a.caller with
    | .receiver .edit | .wordInput | .wordOutput => true
    | .hostOutput => a.writeOk && !a.writeErr
    | _ => false
  guard <| root.program.procs.all fun p => p.decl.nativeLeaf.isNone &&
    !p.decl.slots.any (·.ty.isBorrowed) && p.code.all fun
      | .ret _ | .jump _ => true
      | .step op _ _ => match op with
        | .set .. | .bin .. | .cmp .. | .pack .. | .unpack .. | .slen .. | .scap ..
        | .stake .. | .call _ _ _ [] => true
        | _ => false
      | .fault => false
  return receiver

private def refuse (tests : List String) : String :=
  if tests.isEmpty then "" else
    s!"  if ({String.intercalate " || " tests}) return {EntryStatus.noTransfer.code};\n"

private def wrapper (l : Lowering) (root : Root) (args : List ABIArg) (stem : String) : String := Id.run do
  let pointers := args.map fun a =>
    s!"!vv_byte_range_valid(p{a.index}, sizeof({a.objectType})) || (uintptr_t)p{a.index} % _Alignof({a.objectType}) != 0"
  let overlap := (ByteRanges.guardRows (!·.shared) args).flatMap fun (a, partners) =>
    partners.map fun b =>
      let x := s!"(uintptr_t)p{a.index}"
      let y := s!"(uintptr_t)p{b.index}"
      s!"({x} <= {y} ? {y} - {x} < sizeof({a.objectType}) : {x} - {y} < sizeof({b.objectType}))"
  let tests := pointers ++ overlap
  -- Descriptor objects are validated before their payload extents are read.
  -- Read-only payloads may alias each other and other shared objects.
  let byteViews := args.filter (·.caller == .sharedBytes)
  let byteLocals := byteViews.map fun a =>
    s!"  vv_bytes b{a.index}; memcpy(&b{a.index}, p{a.index}, sizeof b{a.index});"
  let writers := if byteViews.isEmpty then [] else args.filter (!·.shared)
  let byteTests := byteViews.flatMap fun a =>
    s!"!vv_byte_range_valid(b{a.index}.data, b{a.index}.len)" ::
      writers.map fun b =>
        s!"vv_byte_ranges_overlap(b{a.index}.data, b{a.index}.len, p{b.index}, sizeof({b.objectType}))"
  let byteGuards := if byteViews.isEmpty then "" else
    String.intercalate "\n" byteLocals ++ "\n" ++ refuse byteTests
  let body := wrapperBody l root.method.proc args
  let fresh := fun (a : ABIArg) => (a.caller == .wordOutput || a.caller == .hostOutput) && a.ok && !a.err
  let placed := if args.any fresh then OutputPlacement.select root.program root.method.proc else []
  let typedBody := if placed.isEmpty && !args.any (·.caller == .hostInput) then body else
    Analysis.withMembers args.length placed fun selected =>
      wrapperBody l root.method.proc args fun a =>
        a.caller == .hostInput || (fresh a && selected a.index)
  let head := fun name (exclusive : Option Nat) =>
    let params := args.map fun a => a.parameterType ++
      (if exclusive == some a.index then "restrict " else "") ++ "p" ++ toString a.index
    "uint32_t " ++ name ++ "(" ++ String.intercalate ", " params ++ ") {\n"
  let positive := args.map fun a => s!"_Static_assert(sizeof({a.objectType}) > 0, \"positive argument object\");"
  return String.intercalate "\n" positive ++ "\n" ++ head (symbol stem) none ++
    refuse tests ++ byteGuards ++ body ++ "}\n" ++
    "__attribute__((visibility(\"hidden\"))) " ++ head (typedSymbol stem) (stagedReceiver root args) ++ typedBody ++ "}\n"

private def methodJson (root : Root) (args : List ABIArg) (stem : String) : JsonOutput.Value :=
  let allocationFree := root.program.procs.all fun proc => proc.code.all fun
    | .step (.alloc ..) .. | .step (.fromWords ..) .. | .step (.init ..) .. |
      .step (.reserve ..) .. | .step (.shrinkTo ..) .. | .step (.sinit ..) .. => false
    | _ => true
  JsonOutput.object [("owner", encode root.method.owner), ("name", encode root.method.name),
    ("procedure", encode root.method.proc), ("symbol", encode (symbol stem)),
    ("typed_symbol", encode (typedSymbol stem)),
    ("mode", encode (root.receiver.elim "static" (fun r => r.2.spelling))),
    ("receiver", encode (root.receiver.map Prod.fst)),
    ("allocation_free", encode allocationFree),
    ("slots", encode (args.map slotJson))]

def bundle (p : Checked) (config : String) : Result (List (String × String)) := do
  let (owners, methods) ← parseConfig p config
  let roots ← methods.mapM (admit p owners)
  let types := owners.map (·.ty) ++ roots.flatMap (fun r => r.program.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout ← Layout.make p types
  let header ← layout.emit p
  let nativeOwners := owners.filter (!·.isHost)
  let reserved := "own_drop" :: nativeOwners.map dropStem
  let names := methods.map fun m => m.owner ++ "_" ++ m.name
  let plans := (roots.zip names).map fun (root, name) =>
    let args := root.args.map (planArg layout root)
    -- Ordinary owner names cannot start with a digit. The owner length also
    -- distinguishes every split of a spelling such as A_B_new.
    let stem := if names.count name > 1 || reserved.contains name then
      s!"{root.method.owner.length}_{name}" else name
    (root, args, stem)
  for (_, host) in layout.hosts do
    if nativeOwners.any (fun o => symbol (dropStem o) == host.dropSymbol) ||
        plans.any (fun (_, _, stem) => symbol stem == host.dropSymbol || typedSymbol stem == host.dropSymbol) then
      throw s!"host destructor '{host.dropSymbol}' conflicts with a generated owning API definition"
  let units ← plans.mapM fun (root,args,stem) => do
    let l ← Lowering.prepare root.program root.method.proc layout.namePrefix false (hostLayout := some layout)
    let code ← l.owningUnit (symbol stem) (wrapper l root args stem)
    return ((stem ++ ".c", code), l.frames.runtime)
  let frameRuntime := units.any (·.2)
  if let some (_, host) := layout.hosts.find? (fun (_, b) => HostABI.runtimeSymbol b.dropSymbol frameRuntime) then
    throw s!"host destructor '{host.dropSymbol}' is reserved by the native runtime"
  let runtime := if frameRuntime then [("frame-runtime.c", "#include \"runtime.c\"\n")] else []
  let byteGeometry := if plans.any (fun (_,args,_) => args.any (·.caller == .sharedBytes)) then
    "  printf(\"@bytes %zu %zu\\n\", sizeof(vv_bytes), _Alignof(vv_bytes));\n" else ""
  let dropBodies := nativeOwners.map fun owner =>
    "void " ++ symbol (dropStem owner) ++ "(void *p) {\n  " ++ layout.ctype owner.ty ++
    " value; memcpy(&value, p, sizeof value);\n  " ++ layout.drop owner.ty "value" ++ "\n}"
  let geometry := nativeOwners.map fun owner =>
    "  printf(\"" ++ owner.name ++ " %zu %zu\\n\", sizeof(" ++ layout.ctype owner.ty ++ "), _Alignof(" ++ layout.ctype owner.ty ++ "));"
  let ownerJson ← owners.mapM fun o => do
    let ownerLayout ← Layout.make p [o.ty]
    return JsonOutput.object [("name", encode o.name),
      ("vive_type", encode o.ty.spelling), ("kind", encode (if o.isHost then "host" else "native")),
      ("host_types", encode (ownerLayout.hosts.map fun (_,b) => b.typeIdentity)),
      ("rust_type", encode o.rustType)]
  let hostJson := layout.hosts.map fun (t,b) => JsonOutput.object [("vive_type", encode t.spelling),
    ("rust_type", encode b.typeIdentity), ("size", encode b.size), ("alignment", encode b.alignment),
    ("drop_symbol", encode b.dropSymbol)]
  let manifest := JsonOutput.object [("profile", encode "experimental-nominal-rust-owned-fault-free"),
    ("status", JsonOutput.object [("no_transfer", encode EntryStatus.noTransfer.code),
      ("worker_err", encode EntryStatus.workerErr.code), ("worker_ok", encode EntryStatus.workerOk.code)]),
    ("owners", encode ownerJson), ("hosts", encode hostJson), ("methods", encode (plans.map fun (root,args,stem) => methodJson root args stem))]
  return [("own_layout.h", "#include \"vive_core.h\"\n#include <string.h>\n" ++ header ++ "\n"),
    ("own_drop.c", "#include \"own_layout.h\"\n" ++ String.intercalate "\n" dropBodies ++ "\n"),
    ("geometry.c", "#include \"own_layout.h\"\n#include <stdio.h>\nint main(void) {\n" ++ String.intercalate "\n" geometry ++ "\n  printf(\"@word %zu %zu\\n\", sizeof(uint64_t), _Alignof(uint64_t));\n  printf(\"@loan %zu %zu\\n\", sizeof(void *), _Alignof(void *));\n" ++ byteGeometry ++ "  return 0;\n}\n"),
    ("manifest.json", manifest.pretty)] ++ units.map Prod.fst ++ runtime

end Vive.Core.Native.HostOwning
