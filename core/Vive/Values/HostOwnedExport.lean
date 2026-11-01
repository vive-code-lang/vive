import Vive.Identifier
import Vive.Values.ByteRanges.Guards
import Vive.Values.Native
import Vive.Values.HostOwned
import Vive.Values.OutputPlacement
import Vive.JsonOutput

namespace Vive.Values.Native.HostOwning
open JsonOutput (encode)

private def lookupProc (p : Checked) (name : String) : Result CheckedProc :=
  (p.procs.find? (fun q => q.decl.name == name)).elim (.error s!"unknown procedure '{name}'") .ok

structure Owner where
  name : String
  ty : Ty
  isHost : Bool

structure Method where
  owner : String
  name : String
  proc : String
  receiver : String

structure Root where
  method : Method
  program : Checked
  decl : Proc
  receiver : Option Nat
  mode : String

private def findSlot (p : Proc) (name : String) : Result (Slot × Nat) := do
  let some pair := p.args.zipIdx.find? (fun (s,_) => s.name == name)
    | throw s!"{p.name}: no formal '{name}'"
  return pair

private partial def movable (p : Checked) (ty : Ty) (active : List Ty := []) : Result Unit :=
  match ty with
  | .word | .owner => pure ()
  | .buf t | .slots t => movable p t active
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

private def ownerFor (owners : List Owner) (ty : Ty) : Result Owner := do
  let some owner := owners.find? (·.ty == ty)
    | throw s!"{ty.spelling}: exported ownership type needs one API type declaration"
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
      let d := (← lookupProc p proc).decl
      let (s,_) ← findSlot d slot
      unless s.ty.owns do throw s!"{name}: API type must own its representation"
      movable p s.ty
      if owners.any (fun o => o.name == name || o.ty == s.ty) then throw "duplicate API owner"
      owners := owners ++ [⟨name,s.ty,(s.ty.hostOwnedBinding p.records).isSome⟩]
    | ["method", owner, name, proc, receiver] =>
      unless Identifier.valid name && name != "as_ref" do throw "invalid or reserved API method name"
      if methods.any (fun m => m.owner == owner && m.name == name) then throw "duplicate API method"
      methods := methods ++ [⟨owner,name,proc,receiver⟩]
    | _ => throw "expected: type API_NAME PROCEDURE SLOT | method API_NAME METHOD PROCEDURE RECEIVER_OR_-"
  unless !owners.isEmpty && !methods.isEmpty do throw "expected API types and methods"
  return (owners, methods)

private def admit (p : Checked) (owners : List Owner) (method : Method) : Result Root := do
  let some owner := owners.find? (·.name == method.owner) | throw "unknown API owner"
  if owner.isHost then throw "methods belong to generated native owners; Rust T remains its original type"
  let lowered ← lowerKeys p method.proc
  let faulty ← lowered.faultingProcs
  unless !faulty.contains method.proc do
    throw s!"{method.proc}: reachable post-lowering Fault path (including callees); owning export refused"
  for f in lowered.procs do
    if f.decl.foreignSymbol.isSome then
      throw s!"{method.proc}: reachable foreign leaf '{f.decl.name}' is outside first owning profile"
  let d := (← lookupProc lowered method.proc).decl
  unless !d.isPrivate && d.params.isEmpty do throw "owning entry must be public and concrete"
  for s in d.args do
    if s.ty.isBorrowed then
      if s.ty == .bytes then
        unless s.live && d.liveOnExit true s && d.liveOnExit false s && s.loanFrom.isNone do
          throw s!"{d.name}.{s.name}: borrowed bytes must be incoming and remain live on both exits"
      else
        let .ref t := s.ty | throw "owning profile supports only read-only owner references and incoming bytes"
        discard <| ownerFor owners t
        if s.live then
          unless d.liveOnExit true s && d.liveOnExit false s && s.loanFrom.isNone do
            throw s!"{d.name}.{s.name}: incoming reference must remain live"
        else
          unless (t.hostOwnedBinding p.records).isSome && s.loanFrom.isSome do
            throw s!"{d.name}.{s.name}: returned loan must refer to a nominal host value"
    else if s.ty != .word then
      movable p s.ty
      discard <| ownerFor owners s.ty
  let (receiver, mode) ← if method.receiver == "-" then pure (none,"static") else do
    let (s,i) ← findSlot d method.receiver
    unless s.live do throw "receiver must be live on entry"
    if s.ty == .ref owner.ty then pure (some i,"shared") else do
      unless s.ty == owner.ty do throw "receiver type differs from API owner"
      pure (some i, if d.liveOnExit true s && d.liveOnExit false s then "mut" else "move")
  for s in d.args do
    if s.ty.isBorrowed && !s.live then
      let some i := receiver | throw "returned loan requires a shared receiver"
      unless mode == "shared" && s.otherOrigins.isEmpty && s.loanFrom == some d.args[i]!.name do
        throw "returned loan must derive from the shared receiver"
  return ⟨method, lowered, d, receiver, mode⟩

/-- One ABI plan determines both entry heads and the Rust caller construction. -/
inductive ABICaller where
  | wordInput | hostInput | controlInput | sharedHost | sharedControl | sharedBytes
  | wordOutput | hostOutput | controlOutput | loanOutput
  | mutReceiver | sharedReceiver | moveReceiver
  deriving BEq

private def ABICaller.spelling : ABICaller → String
  | .wordInput => "word_input" | .hostInput => "host_input" | .controlInput => "control_input"
  | .sharedHost => "shared_host" | .sharedControl => "shared_control" | .sharedBytes => "shared_bytes"
  | .wordOutput => "word_output" | .hostOutput => "host_output"
  | .controlOutput => "control_output" | .loanOutput => "loan_output"
  | .mutReceiver => "mut_receiver" | .sharedReceiver => "shared_receiver" | .moveReceiver => "move_receiver"

structure ABIArg where
  slot : Slot
  index : Nat
  kind : String
  apiType : String
  objectType : String
  parameterType : String
  caller : ABICaller
  shared : Bool
  writeOk : Bool
  writeErr : Bool

private def symbol (stem : String) := "vive_host_" ++ stem
private def typedSymbol (stem : String) := "vive_typed_" ++ stem
private def dropStem (owner : Owner) := "drop_" ++ owner.name

private def planArg (layout : Layout) (owners : List Owner) (root : Root) (s : Slot) (i : Nat) : Result ABIArg := do
  let (kind, apiType) ← if s.ty == .word then pure ("word", "u64") else
    match s.ty with
    | .bytes => pure ("bytes", "bytes")
    | .ref t => pure ("ref", (← ownerFor owners t).name)
    | t => do
      let owner ← ownerFor owners t
      pure ((if owner.isHost then "host" else "owner"), owner.name)
  let objectTy := match s.ty with | .ref t => if s.live then t else s.ty | t => t
  let shared := s.ty.isBorrowed && s.live
  let caller ← if root.receiver == some i then
    match root.mode with
    | "mut" => pure ABICaller.mutReceiver
    | "shared" => pure ABICaller.sharedReceiver
    | "move" => pure ABICaller.moveReceiver
    | _ => throw "invalid ABI receiver mode"
  else if shared then
    pure (if s.ty == .bytes then ABICaller.sharedBytes
      else if (objectTy.hostOwnedBinding root.program.records).isSome then ABICaller.sharedHost else ABICaller.sharedControl)
  else if !s.live then
    pure (if kind == "word" then ABICaller.wordOutput else if kind == "ref" then ABICaller.loanOutput
      else if kind == "host" then ABICaller.hostOutput else ABICaller.controlOutput)
  else pure (if kind == "word" then ABICaller.wordInput else if kind == "host" then ABICaller.hostInput else ABICaller.controlInput)
  let parameter := if kind == "word" then "uint64_t *" else if shared then "const void *"
    else if caller == .loanOutput then "const void **" else "void *"
  return ⟨s, i, kind, apiType, layout.ctype objectTy, parameter, caller, shared,
    !shared && root.decl.liveOnExit true s, !shared && root.decl.liveOnExit false s⟩

private def slotJson (d : Proc) (arg : ABIArg) : JsonOutput.Value :=
  let s := arg.slot
  let representation := if !s.live then "uninitialized_output" else if arg.kind == "word" then "valid_scalar"
    else if arg.kind == "bytes" then "valid_borrowed_bytes_descriptor"
    else if arg.kind == "host" || arg.caller == .sharedHost then "valid_host_maybe_padding" else "valid_control_maybe_padding"
  JsonOutput.object [
    ("index", encode arg.index), ("name", encode s.name), ("kind", encode arg.kind),
    ("type", encode arg.apiType), ("vive_type", encode s.ty.spelling),
    ("live", encode s.live), ("ok", encode (d.liveOnExit true s)),
    ("err", encode (d.liveOnExit false s)), ("loan_from", encode s.loanFrom),
    ("abi", JsonOutput.object [("caller", encode arg.caller.spelling),
      ("object_c_type", encode arg.objectType), ("parameter_c_type", encode arg.parameterType),
      ("shared", encode arg.shared), ("write_ok", encode arg.writeOk), ("write_err", encode arg.writeErr),
      ("representation", encode representation)])]

/-- Exactly one body supplies local setup, worker invocation and both writebacks. -/
private def wrapperBody (l : Lowering) (name : String) (args : List ABIArg) (placed : List Nat := []) : String :=
  let layout := l.layout
  let valueInputs := l.inputs.getD name []
  let (bankInit, banks) := HostABI.bankFrame args.length
  let banked := l.frames.banked name
  let locals := (args.filter fun a => !placed.contains a.index).map fun arg =>
    let s := arg.slot
    let n := toString arg.index
    match arg.caller with
    | .sharedHost => "  " ++ layout.ctype s.ty ++ " x" ++ n ++ " = p" ++ n ++ ";"
    | .sharedBytes => "  vv_bytes x" ++ n ++ "; memcpy(&x" ++ n ++ ", p" ++ n ++ ", sizeof x" ++ n ++ ");"
    | .sharedControl | .sharedReceiver =>
      "  " ++ arg.objectType ++ " r" ++ n ++ "; memcpy(&r" ++ n ++ ", p" ++ n ++ ", sizeof r" ++ n ++ ");\n  " ++
        layout.ctype s.ty ++ " x" ++ n ++ " = &r" ++ n ++ ";"
    | _ => "  " ++ layout.ctype s.ty ++ " x" ++ n ++ ";" ++
        (if s.live then " memcpy(&x" ++ n ++ ", p" ++ n ++ ", sizeof x" ++ n ++ ");" else "")
  let writes := args.filterMap fun arg =>
    if placed.contains arg.index || (!arg.writeOk && !arg.writeErr) then none else
      let lead := if arg.writeOk && arg.writeErr then "  " else if arg.writeOk then "  if (ok) " else "  if (!ok) "
      let n := toString arg.index
      let write := if arg.caller == .loanOutput then "*p" ++ n ++ " = x" ++ n ++ ";" else
        "memcpy(p" ++ n ++ ", &x" ++ n ++ ", sizeof x" ++ n ++ ");"
      some (lead ++ write)
  let actuals := args.map fun a =>
    if placed.contains a.index then "(" ++ layout.ctype a.slot.ty ++ " *)p" ++ toString a.index
    else (if valueInputs.contains a.index then "x" else "&x") ++ toString a.index
  let target := procName layout.namePrefix l.names name
  let call := "  bool ok = " ++ target ++ "(" ++ String.intercalate ", " ((if banked then [banks] else []) ++ actuals) ++ ");"
  let dispose := if banked then [s!"  vive_dispose(rows, {args.length});"] else []
  String.intercalate "\n" ((if banked then bankInit else []) ++ locals ++ [call] ++ dispose ++ writes ++ ["  return ok ? 2 : 1;\n"])


/-- The worker receives a local receiver snapshot. These operations access
    only worker frames, separate outputs and the receiver's owned slot backing.
    Opaque transfers copy the representation without calling its destructor. -/
private def stagedReceiver (root : Root) (args : List ABIArg) : Option Nat := do
  let receiver ← args.find? (·.caller == .mutReceiver)
  guard <| args.all fun a => match a.caller with
    | .mutReceiver | .wordInput | .wordOutput => true
    | .hostOutput => a.writeOk && !a.writeErr
    | _ => false
  guard <| root.program.procs.all fun p => p.decl.foreignSymbol.isNone &&
    !p.decl.slots.any (·.ty.isBorrowed) && p.code.all fun
      | .ret _ | .jump _ => true
      | .step op _ _ => match op with
        | .set .. | .bin .. | .cmp .. | .pack .. | .unpack .. | .slen .. | .scap ..
        | .stake .. | .call _ _ _ [] => true
        | _ => false
      | .fault => false
  return receiver.index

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
  let byteTests := byteViews.flatMap fun a =>
    s!"!vv_byte_range_valid(b{a.index}.data, b{a.index}.len)" ::
      (args.filter (!·.shared)).map fun b =>
        s!"vv_byte_ranges_overlap(b{a.index}.data, b{a.index}.len, p{b.index}, sizeof({b.objectType}))"
  let byteGuards := String.intercalate "\n" byteLocals ++
    (if byteTests.isEmpty then "" else "\n  if (" ++ String.intercalate " || " byteTests ++ ") return 0;\n")
  let body := wrapperBody l root.decl.name args
  let placed := (OutputPlacement.select root.program root.decl.name).filter fun i =>
    args.any fun a => a.index == i && (a.caller == .wordOutput || a.caller == .hostOutput) &&
      !a.slot.live && a.writeOk && !a.writeErr
  let residentInputs := (args.filter fun a => a.caller == .hostInput).map (·.index)
  let typedBody := wrapperBody l root.decl.name args (placed ++ residentInputs)
  let head := fun name (exclusive : Option Nat) =>
    let params := args.map fun a => a.parameterType ++
      (if exclusive == some a.index then "restrict " else "") ++ "p" ++ toString a.index
    "uint32_t " ++ name ++ "(" ++ String.intercalate ", " params ++ ") {\n"
  let positive := args.map fun a => s!"_Static_assert(sizeof({a.objectType}) > 0, \"positive argument object\");"
  return String.intercalate "\n" positive ++ "\n" ++ head (symbol stem) none ++
    (if tests.isEmpty then "" else "  if (" ++ String.intercalate " || " tests ++ ") return 0;\n") ++ byteGuards ++ body ++ "}\n" ++
    "__attribute__((visibility(\"hidden\"))) " ++ head (typedSymbol stem) (stagedReceiver root args) ++ typedBody ++ "}\n"

def bundle (p : Checked) (config : String) : Result (List (String × String)) := do
  let (owners, methods) ← parseConfig p config
  let roots ← methods.mapM (admit p owners)
  let types := owners.map (·.ty) ++ roots.flatMap (fun r => r.program.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout ← Layout.make p types
  let header ← layout.emit p
  let nativeOwners := owners.filter (!·.isHost)
  let reserved := "own_drop" :: nativeOwners.map dropStem
  let names := methods.map fun m => m.owner ++ "_" ++ m.name
  let plans ← (roots.zip names).mapM fun (root, name) => do
    let args ← root.decl.args.zipIdx.mapM fun (s,i) => planArg layout owners root s i
    -- Ordinary owner names cannot start with a digit. The owner length also
    -- distinguishes every split of a spelling such as A_B_new.
    let stem := if names.count name > 1 || reserved.contains name then
      s!"{root.method.owner.length}_{name}" else name
    return (root, args, stem)
  for (_, host) in layout.hosts do
    if nativeOwners.any (fun o => symbol (dropStem o) == host.dropSymbol) ||
        plans.any (fun (_, _, stem) => symbol stem == host.dropSymbol || typedSymbol stem == host.dropSymbol) then
      throw s!"host destructor '{host.dropSymbol}' conflicts with a generated owning API definition"
  let units ← plans.mapM fun (root,args,stem) => do
    let l ← Lowering.prepare root.program root.decl.name layout.namePrefix false (hostLayout := some layout)
    let code ← l.owningUnit (symbol stem) (wrapper l root args stem)
    return ((stem ++ ".c", code), l.frames.runtime)
  let runtime := if units.any (·.2) then [("frame_runtime.c", "#include \"runtime.c\"\n")] else []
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
      ("rust_type", encode ((o.ty.hostOwnedBinding p.records).map (·.typeIdentity)))]
  let hostJson := layout.hosts.map fun (t,b) => JsonOutput.object [("vive_type", encode t.spelling),
    ("rust_type", encode b.typeIdentity), ("size", encode b.size), ("alignment", encode b.alignment),
    ("drop_symbol", encode b.dropSymbol)]
  let methodJson ← plans.mapM fun (root,args,stem) => do
    let allocationFree := root.program.procs.all fun proc => proc.code.all fun
      | .step (.alloc ..) .. | .step (.fromWords ..) .. | .step (.init ..) .. |
        .step (.reserve ..) .. | .step (.shrinkTo ..) .. | .step (.sinit ..) .. => false
      | _ => true
    return JsonOutput.object [("owner", encode root.method.owner), ("name", encode root.method.name),
      ("procedure", encode root.method.proc), ("symbol", encode (symbol stem)),
      ("typed_symbol", encode (typedSymbol stem)), ("mode", encode root.mode), ("receiver", encode root.receiver),
      ("allocation_free", encode allocationFree),
      ("slots", encode (args.map (slotJson root.decl)))]
  let manifest := JsonOutput.object [("profile", encode "experimental-nominal-rust-owned-fault-free"),
    ("status", JsonOutput.object [("no_transfer", encode (0 : Nat)), ("worker_err", encode (1 : Nat)), ("worker_ok", encode (2 : Nat))]),
    ("owners", encode ownerJson), ("hosts", encode hostJson), ("methods", encode methodJson)]
  return [("own_layout.h", "#include \"values.h\"\n#include <string.h>\n" ++ header ++ "\n"),
    ("own_drop.c", "#include \"own_layout.h\"\n" ++ String.intercalate "\n" dropBodies ++ "\n"),
    ("geometry.c", "#include \"own_layout.h\"\n#include <stdio.h>\nint main(void) {\n" ++ String.intercalate "\n" geometry ++ "\n  printf(\"@word %zu %zu\\n\", sizeof(uint64_t), _Alignof(uint64_t));\n  printf(\"@loan %zu %zu\\n\", sizeof(void *), _Alignof(void *));\n" ++ byteGeometry ++ "  return 0;\n}\n"),
    ("manifest.json", manifest.pretty)] ++ units.map Prod.fst ++ runtime

end Vive.Values.Native.HostOwning

