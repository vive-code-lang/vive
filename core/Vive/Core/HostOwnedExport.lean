-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteRanges.Guards
import Vive.Core.HostOwned
import Vive.Core.Native.HostABI.Worker
import Vive.Core.Native.HostOwning.Admission
import Vive.Core.Native.HostOwning.Worker
import Vive.Core.OutputPlacement
import Vive.JsonOutput

/-! Emit the raw and typed C entries and the corresponding Rust binding plan. -/
namespace Vive.Core.Native.HostOwning
open HostOwned (EntryStatus)
open JsonOutput (encode)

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

private structure Entry where
  root : Root
  args : List ABIArg
  file : String
  raw : String
  typed : String

private def entries (layout : Layout) (roots : List Root) (drops : List String) : List Entry :=
  let names := roots.map fun r => r.method.owner ++ "_" ++ r.method.name
  let collisions := ("own_drop" :: drops ++ names).foldl (fun (seen : Std.HashMap String Bool) name =>
    seen.alter name (fun prior => some prior.isSome)) {}
  roots.zipWith (fun root name =>
    -- No owner starts with a digit. Its length distinguishes splits of A_B_new.
    let stem := if collisions[name]! then s!"{root.method.owner.length}_{name}" else name
    ⟨root, root.args.map (planArg layout root), stem ++ ".c", symbol stem, typedSymbol stem⟩) names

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

private def wrapper (l : Lowering) (entry : Entry) : String := Id.run do
  let root := entry.root
  let args := entry.args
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
  return String.intercalate "\n" positive ++ "\n" ++ head entry.raw none ++
    refuse tests ++ byteGuards ++ body ++ "}\n" ++
    "__attribute__((visibility(\"hidden\"))) " ++ head entry.typed (stagedReceiver root args) ++ typedBody ++ "}\n"

private def methodJson (entry : Entry) : JsonOutput.Value :=
  let root := entry.root
  let allocationFree := root.program.procs.all fun proc => proc.code.all fun
    | .step (.alloc ..) .. | .step (.fromWords ..) .. | .step (.init ..) .. |
      .step (.reserve ..) .. | .step (.shrinkTo ..) .. | .step (.sinit ..) .. => false
    | _ => true
  JsonOutput.object [("owner", encode root.method.owner), ("name", encode root.method.name),
    ("procedure", encode root.method.sourceName), ("symbol", encode entry.raw),
    ("typed_symbol", encode entry.typed),
    ("mode", encode (root.receiver.elim "static" (fun r => r.2.spelling))),
    ("receiver", encode (root.receiver.map Prod.fst)),
    ("allocation_free", encode allocationFree),
    ("slots", encode (entry.args.map slotJson))]

/-- Aliases share the optimized worker but keep their own receiver, symbol and
    wrapper. Release the lowering after the final alias of each procedure. -/
private def emitUnits (layout : Layout) (plans : List Entry) : Result (List (String × String) × Bool) := do
  let last := Std.HashMap.ofList (plans.map fun e => (e.root.method.proc, e.raw))
  let mut workers : Std.HashMap String Lowering := {}
  let mut units := #[]
  let mut frameRuntime := false
  for e in plans do
    let proc := e.root.method.proc
    let l ← match workers[proc]? with
      | some l => pure l
      | none => Lowering.prepare e.root.program proc layout.namePrefix false (layoutFor := fun _ => pure layout)
    workers := if last[proc]! == e.raw then workers.erase proc else workers.insert proc l
    let code ← l.owningUnit e.raw (wrapper l e)
    units := units.push (e.file, code)
    frameRuntime := frameRuntime || l.frames.runtime
  return (units.toList, frameRuntime)

def bundle (p : Checked) (config : String) (entry : String → Result String := pure) : Result (List (String × String)) := do
  let (owners, roots) ← select p config entry
  let types := owners.map (·.ty) ++ roots.flatMap (fun r => r.program.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout ← Layout.qualified p types
  let header ← layout.emit p
  let nativeOwners := owners.filter (!·.isHost)
  let drops := nativeOwners.map dropStem
  let plans := entries layout roots drops
  if !layout.hosts.isEmpty then
    let symbols := drops.map symbol ++ plans.flatMap fun e => [e.raw,e.typed]
    let conflict := Analysis.withMembers layout.hosts.length symbols fun generated =>
      layout.hosts.find? fun (_, host) => generated host.dropSymbol
    if let some (_, host) := conflict then
      throw s!"host destructor '{host.dropSymbol}' conflicts with a generated owning API definition"
  let (units, frameRuntime) ← emitUnits layout plans
  if let some (_, host) := layout.hosts.find? (fun (_, b) => HostABI.runtimeSymbol b.dropSymbol) then
    throw s!"host destructor '{host.dropSymbol}' is reserved by the native runtime"
  let runtime := if frameRuntime then [("frame-runtime.c", "#include \"runtime.c\"\n")] else []
  let byteGeometry := if plans.any (fun e => e.args.any (·.caller == .sharedBytes)) then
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
    ("owners", encode ownerJson), ("hosts", encode hostJson), ("methods", encode (plans.map methodJson))]
  return [("own_layout.h", "#include \"vive_core.h\"\n#include <string.h>\n" ++ header ++ "\n"),
    ("own_drop.c", "#include \"own_layout.h\"\n" ++ String.intercalate "\n" dropBodies ++ "\n"),
    ("geometry.c", "#include \"own_layout.h\"\n#include <stdio.h>\nint main(void) {\n" ++ String.intercalate "\n" geometry ++ "\n  printf(\"@word %zu %zu\\n\", sizeof(uint64_t), _Alignof(uint64_t));\n  printf(\"@loan %zu %zu\\n\", sizeof(void *), _Alignof(void *));\n" ++ byteGeometry ++ "  return 0;\n}\n"),
    ("manifest.json", manifest.pretty)] ++ units ++ runtime

end Vive.Core.Native.HostOwning
