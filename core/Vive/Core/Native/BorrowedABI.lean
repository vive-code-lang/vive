-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.HostABI
import Vive.Core.SlotUse
import Vive.HostView.Rust

/-! A synchronous native entry borrows caller storage for the duration of the call.
    The status selects which scalar fields of its result are initialized. -/
namespace Vive.Core.Native.BorrowedABI
open HostView

structure Request where
  host : Option String := none
  members : List Member := []

private def tuple (items : List String) : String := match items with
  | [item] => item
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

private def view (t : Ty) : Bool := t.isMemoryView || t == .owner || t == .host .text

private def rustType : Ty → String
  | .integer d => d.rep.spelling
  | .octet => "u8"
  | .boolean => "bool"
  | .host h => Rust.ty h
  | .owner | .span => "&'call [u64]"
  | .bytes | .packedBytes false _ => "&'call [u8]"
  | .mutbytes | .packedBytes true _ => "&'call mut [u8]"
  | _ => "u64"

private def table (schema : List Record) (concrete : Option String) (symbol : String) (members : List Member) : String := Id.run do
  let mut fields := ["text_at: unsafe extern \"C-unwind\" fn(*const u8, usize) -> RawSlice,"]
  let mut entries := ["text_at: text_at,"]
  let mut methods := ["unsafe extern \"C-unwind\" fn text_at(p: *const u8, i: usize) -> RawSlice {",
    "    let value = unsafe { &*p.cast::<String>().add(i) };",
    "    RawSlice { data: value.as_ptr(), len: value.len() }", "}"]
  for r in schema do
    let name := Rust.associated r.name
    let stride := Projection.stride schema r.name
    fields := fields ++ [stride ++ ": usize,"]
    entries := entries ++ [stride ++ ": core::mem::size_of::<H::" ++ name ++ ">(),"]
    for f in r.fields do
      let key := Projection.field schema r.name f.name
      let output := Rust.rawType f.ty
      fields := fields ++ [key ++ ": unsafe extern \"C-unwind\" fn(*const u8) -> " ++ output ++ ","]
      entries := entries ++ [key ++ ": " ++ key ++ "::<H>,"]
      if (Member.find? members r.name f.name).isSome then continue
      methods := methods ++ ["unsafe extern \"C-unwind\" fn " ++ key ++ "<H: Host>(p: *const u8) -> " ++ output ++ " {",
        "    let value = H::" ++ Rust.accessor schema r.name f.name ++ "(unsafe { &*p.cast::<H::" ++ name ++ ">() });",
        "    " ++ Rust.encode "value" f.ty, "}"]
  if concrete.isSome then
    let symbol := Projection.adapterPrefix symbol
    let attr := fun key => "#[unsafe(export_name = \"" ++ symbol ++ "_" ++ key ++ "\")]"
    methods := methods ++ [attr "text_at", "unsafe extern \"C-unwind\" fn bound_text(p: *const u8, i: usize) -> RawSlice { unsafe { text_at(p, i) } }"]
    if !members.isEmpty then
      methods := methods ++ [attr "text_stride", "static TEXT_STRIDE: usize = core::mem::size_of::<self::alloc::string::String>();"]
    for r in schema do
      let width := Projection.stride schema r.name
      methods := methods ++ [attr width, "static " ++ width.toUpper ++ ": usize = core::mem::size_of::<<BoundHost as Host>::" ++ Rust.associated r.name ++ ">();"]
      for f in r.fields do
        let key := Projection.field schema r.name f.name
        if let some m := Member.find? members r.name f.name then
          methods := methods ++ Rust.memberGetter symbol key r.name f.ty m
          continue
        methods := methods ++ [attr key, "unsafe extern \"C-unwind\" fn bound_" ++ key ++ "(p: *const u8) -> " ++ Rust.rawType f.ty ++
          " { unsafe { " ++ key ++ "::<BoundHost>(p) } }"]
    return String.intercalate "\n" (["#[repr(C)]", "struct RawSlice { data: *const u8, len: usize }"] ++ methods)
  let generics := if schema.isEmpty then "" else "<H: Host>"
  return String.intercalate "\n" (["#[repr(C)]", "struct RawSlice { data: *const u8, len: usize }",
    "#[repr(C)]", "struct HostApi {"] ++ fields ++ ["}"] ++ methods ++
    ["fn host_api" ++ generics ++ "() -> &'static HostApi {", "    &HostApi {"] ++ entries ++ ["    }", "}"])

private def rustArgument (s : Slot) (i : Nat) : List String × List String := Id.run do
  let x := "x" ++ toString i
  if view s.ty || (s.ty matches .host (.slice _)) then
    let element := if s.ty == .owner || s.ty == .span then "u64" else "u8"
    let (ptr,asPtr) := if s.ty.byteCarrier == .mutbytes then ("*mut ", ".as_mut_ptr()") else ("*const ", ".as_ptr()")
    return ([x ++ ": " ++ ptr ++ element, s!"n{i}: usize"], [x ++ asPtr ++ ".cast()", x ++ ".len()"])
  if s.ty matches .host (.record _) then return ([x ++ ": *const u8"],[Rust.encode x s.ty])
  return ([x ++ ": " ++ rustType s.ty], [x])

private def cArgument (layout : Layout) (s : Slot) (i : Nat) : List String × List String := Id.run do
  let x := "x" ++ toString i
  if s.ty matches .host (.record _) then
    return ([s!"const void *p{i}"], ["  vv_host_ref " ++ x ++ " = { " ++ s!"p{i}, api" ++ " };"])
  if view s.ty || (s.ty matches .host (.slice _)) then
    let ty := if s.ty == .owner || s.ty == .span then "const uint64_t" else
      if s.ty.byteCarrier == .mutbytes then "uint8_t" else if s.ty matches .host (.slice _) then "const void" else "const uint8_t"
    let pointer := if s.ty == .owner then "(uint64_t *)" else ""
    let extra := if s.ty matches .host (.slice _) then ", api" else ""
    return ([s!"{ty} *p{i}", s!"size_t n{i}"], ["  " ++ layout.ctype s.ty ++ " " ++ x ++ " = {" ++ pointer ++ s!"p{i}, n{i}" ++ extra ++ "};"])
  return ([layout.ctype s.ty ++ " " ++ x], [])

private def rustResult (outputs : List (Slot × Nat)) (decl : Proc) : String × String := Id.run do
  let slots := fun ok => outputs.filter fun (s, _) => decl.liveOnExit ok s
  let types := fun (xs : List (Slot × Nat)) => xs.map fun (s, _) => rustType s.ty
  let values := fun (xs : List (Slot × Nat)) => xs.map fun (_, i) => s!"out.f{i}"
  let yes := slots true
  let no := slots false
  if no.isEmpty then return ("Option<" ++ tuple (types yes) ++ ">", "if out.ok { Some(" ++ tuple (values yes) ++ ") } else { None }")
  if yes.map Prod.snd == no.map Prod.snd then return (tuple ("bool" :: types yes), tuple ("out.ok" :: values yes))
  return ("Result<" ++ tuple (types yes) ++ ", " ++ tuple (types no) ++ ">",
    "if out.ok { Ok(" ++ tuple (values yes) ++ ") } else { Err(" ++ tuple (values no) ++ ") }")

/-- A retained word owner can be lent as a slice only when the reachable workers
    read its extent or elements, or pass it to another such formal. -/
private def checkOwnerBorrows (graph : Checked) : Result Unit := do
  for q in graph.procs do
    for (s,i) in q.decl.slots.zipIdx do
      if s.ty != .owner then continue
      unless i < q.decl.args.length && s.live && q.decl.liveOnExit true s && q.decl.liveOnExit false s do
        throw "a borrowed word owner must be retained on both exits"
      for ins in q.code do
        if let .step op .. := ins then
          match op with
          | .len _ v | .load _ v _ => if i == v then continue
          | .call .. => continue
          | _ => pure ()
          unless SlotUse.disjoint i op do throw "a shared word slice cannot lend a writable owner"

/-- A one-field record used only as an entry root can cross as its borrowed slice.
    A nested occurrence would require the Rust record representation at the same reads. -/
private def entryViews (layout : Layout) (decl : Proc) (members : List Member) : List (String × String) :=
  layout.hostViews.filterMap fun r => do
    let [f] := r.fields | none
    let .host (.slice (.record _)) := f.ty | none
    let _ ← Member.find? members r.name f.name
    let ty := Ty.host (.record r.name)
    guard (decl.args.any (fun s => s.live && s.ty == ty))
    guard (!layout.types.contains (.host (.slice (.record r.name))))
    guard (!layout.hostViews.any (fun parent => parent.fields.any (fun slot => slot.ty == ty || slot.ty == .host (.slice (.record r.name)))))
    return (r.name, Projection.field layout.hostViews r.name f.name)

def region (prefix_ : List String) (target ty yes no : String) : Mask.Region where
  prepare := "  bool ok;" :: prefix_
  invoke := "  ok = " ++ target ++ ";"
  publish := ["  " ++ ty ++ " reply = ok ? " ++ yes ++ " : " ++ no ++ ";"]

def finish (protect : Bool) (prefix_ : List String) (target ty yes no : String) :=
  if protect then Mask.render (Mask.parent ("(" ++ ty ++ "){0}") "reply" (region prefix_ target ty yes no))
  else String.intercalate "\n" (prefix_ ++ ["  if (" ++ target ++ ") return " ++ yes ++ ";","  return " ++ no ++ ";"])

private def checkedOutputs (m : Module) (proc : CheckedProc) (symbol : String)
    (request : Request) : Result (List (Slot × Nat)) := do
  let decl := proc.decl
  HostABI.checkEdits m proc
  HostABI.checkSymbol symbol m.frames.runtime
  if !m.layout.allocators.isEmpty || m.graph.procs.any (·.decl.needsHost) then throw "a safe Rust binding cannot call a foreign provider"
  let outputs := (← decl.hostEntryResults true).filter fun (s,_) => decl.liveOnExit true s || decl.liveOnExit false s
  if decl.args.any (·.ty == .owner) then checkOwnerBorrows m.graph
  if m.frames.banked decl.name || m.faulty.contains decl.name then throw "Rust bindings require an ordinary return without scheduler banks or faults"
  if request.host.isSome && m.layout.hostViews.isEmpty then throw "a concrete host binding needs a declared host record"
  Member.validate request.members m.graph.records
  return outputs

def render (m : Module) (proc : CheckedProc) (symbol : String) (request : Request := {})
    (protect := Mask.required m.graph) : Result HostABI.Wrapper := do
  let concrete := request.host
  let decl := proc.decl
  let outputs ← checkedOutputs m proc symbol request
  let inputs := decl.args.zipIdx.filter (·.1.live)
  let projected := m.layout.types.any fun t => t matches .host (.record _) | .host (.slice _)
  let schema := m.layout.hostViews
  let members := request.members.filter fun member => schema.any (·.name == member.record)
  let rootViews := entryViews m.layout decl members
  let root := fun (s : Slot) => match s.ty with | .host (.record r) => rootViews.lookup r | _ => none
  let shapes := memberShapes schema members
  let (foreigns, context) := if concrete.isSome then Projection.direct schema symbol members rootViews shapes else ([], [])
  let needsTable := projected && concrete.isNone
  let cs := inputs.map fun (s,i) =>
    if (root s).isSome then
      ([s!"const void *p{i}", s!"size_t n{i}"], ["  const vv_slice view" ++ toString i ++ " = {" ++ s!"p{i}, n{i}" ++ "};",
        "  vv_host_ref x" ++ toString i ++ " = {&view" ++ toString i ++ ", api};"])
    else cArgument m.layout s i
  let rs := inputs.map fun (s,i) =>
    if (root s).isSome then ([s!"p{i}: *const u8", s!"n{i}: usize"], [s!"view{i}.data", s!"view{i}.len"])
    else rustArgument s i
  let borrowedRoots := inputs.filterMap fun (s,i) => (root s).map fun key => s!"    let view{i} = member_{key}(x{i});"
  let joined := String.intercalate ", "
  let resultName := symbol ++ "_result"
  let fields := (if m.fpEnvironment then ["  bool admitted;"] else []) ++ outputs.map fun (s,i) => s!"  {m.layout.ctype s.ty} f{i};"
  let ret := fun ok =>
    let members := outputs.filterMap fun (s,i) => if decl.liveOnExit ok s then some s!".f{i} = x{i}" else none
    "(struct " ++ resultName ++ "){ " ++ joined ((".ok = " ++ toString ok) :: (if m.fpEnvironment then [".admitted = true"] else []) ++ members) ++ " }"
  let args := decl.args.zipIdx.map fun (_,i) => (if (m.inputs.getD decl.name []).contains i then "" else "&") ++ s!"x{i}"
  let target := m.symbol decl.name ++ "(" ++ joined args ++ ")"
  let params := (if needsTable then ["const struct vv_host_api *api"] else []) ++ cs.flatMap Prod.fst
  let locals := (vacantParams decl.args.zipIdx).map fun (s,i) => s!"  {m.layout.ctype s.ty} x{i};"
  let shapedName := Projection.adapterPrefix symbol ++ "_layout"
  let comparesText := !schema.isEmpty && m.graph.procs.any fun q => q.code.any fun ins => ins matches .step (.host (.textEq ..)) ..
  -- Each entry supplies a constant projection table. Inline this call so Clang can
  -- substitute its getters throughout the worker even when several entries share it.
  let signature := fun name => "struct " ++ resultName ++ " " ++ name ++ "(" ++ HostABI.cParameters params ++ ")"
  let invalid := inputs.flatMap fun (s,i) => match s.ty with
    | .integer d => Integer.invalid d s!"x{i}"
    | _ => []
  let inlineCall := if shapes.isEmpty then [] else ["#if defined(__clang__)", "  [[clang::always_inline]]", "#endif"]
  let end_ := finish protect inlineCall target ("struct " ++ resultName) (ret true) (ret false)
  let wrapper := fun name useShape =>
    [(if useShape then "__attribute__((visibility(\"hidden\"))) " else "") ++ signature name ++ " {"] ++
    (if shapes.isEmpty then [] else ["  const bool shaped = " ++ toString useShape ++ ";"]) ++
    (if m.fpEnvironment then ["  if (!vv_ieee_admitted()) return (struct " ++ resultName ++ "){0};"] else []) ++
    (invalid.map fun test => "  if (" ++ test ++ ") return (struct " ++ resultName ++ "){0};") ++
    context ++ cs.flatMap Prod.snd ++ locals ++
    [end_, "}"]
  let resultType := HostABI.resultType symbol fields
  let code := String.intercalate "\n" (foreigns ++ [resultType] ++
    wrapper symbol false ++ (if shapes.isEmpty then [] else wrapper shapedName true))
  let declaration := signature symbol ++ ";"
  let publicHeader := HostABI.hostHeaderStart symbol ++ HostABI.resultIncludes ++
    (if needsTable then "struct vv_host_api;\n" else "") ++
    resultType ++ HostABI.cLinkage declaration ++ "#endif\n"
  let (returnType, convert) := rustResult outputs decl
  let generics := if schema.isEmpty || concrete.isSome then "'call" else "'call, H: Host"
  let resolve := fun (t : String) => if concrete.isSome then t.replace "H::" "<BoundHost as Host>::" else t
  let safe := inputs.map fun (s,i) => s!"x{i}: {resolve (rustType s.ty)}"
  let raw := (if needsTable then ["api: *const HostApi"] else []) ++ rs.flatMap Prod.fst
  let actual := (if needsTable then [if schema.isEmpty then "host_api()" else "host_api::<H>()"] else []) ++ rs.flatMap Prod.snd
  let hostTrait := if schema.isEmpty then [] else
    [Rust.protocol schema comparesText members] ++ (if comparesText then ["pub const INLINE_TEXT_BYTES: usize = 16;"] else [])
  let tags := members.filterMap fun member => member.variant.map fun (_, v) =>
    "#[allow(non_camel_case_types)] type " ++ Rust.tagType (Projection.field schema member.record member.field) ++ " = " ++
    String.intercalate "::" (v.splitOn "::").dropLast ++ ";"
  let mirrors := shapes.flatMap fun shape =>
    ["#[repr(C)] struct " ++ shape.tag ++ " {"] ++ (shape.columns.map fun col => col.key ++ ": " ++ col.rustType ++ ",") ++ ["}"]
  let matchesLayout := shapes.flatMap fun shape =>
    let actual := "<BoundHost as Host>::" ++ Rust.associated shape.record
    ["core::mem::size_of::<" ++ actual ++ ">() == core::mem::size_of::<" ++ shape.tag ++ ">()"] ++
    (shape.columns.map fun col => "core::mem::offset_of!(" ++ actual ++ ", " ++ col.source.path ++ ") == core::mem::offset_of!(" ++ shape.tag ++ ", " ++ col.key ++ ")")
  let call := fun name => name ++ "(" ++ joined actual ++ ")"
  let invoke := if shapes.isEmpty then call "entry" else
    "if MATCHES_LAYOUT { " ++ call "entry_layout" ++ " } else { " ++ call "entry" ++ " }"
  let binding := String.intercalate "\n" (hostTrait ++ tags ++ concrete.toList.map (fun name => "type BoundHost = " ++ name ++ ";") ++ ["#[allow(unsafe_code, non_snake_case, dead_code)]", "mod binding {", "#[allow(unused_imports)] use super::*;"] ++
    (if members.isEmpty then [] else ["extern crate alloc;"]) ++ (if projected then [table schema concrete symbol members] else []) ++ mirrors ++
    (if shapes.isEmpty then [] else ["const MATCHES_LAYOUT: bool = " ++ String.intercalate " &&\n    " matchesLayout ++ ";"]) ++ ["#[repr(C)]", "struct Output { ok: bool,"] ++
    (if m.fpEnvironment then ["admitted: bool,"] else []) ++ outputs.map (fun (s,i) => s!"f{i}: {rustType s.ty},") ++ ["}", "unsafe extern \"C-unwind\" {", s!"#[link_name = \"{symbol}\"]",
    "fn entry(" ++ joined raw ++ ") -> Output;"] ++
    (if shapes.isEmpty then [] else [s!"#[link_name = \"{shapedName}\"]", "fn entry_layout(" ++ joined raw ++ ") -> Output;"]) ++
    ["}", "#[inline]",
    "pub fn evaluate<" ++ generics ++ ">(" ++ joined safe ++ ") -> " ++ returnType ++ (if concrete.isSome then "" else Rust.bounds schema) ++ " {"] ++ borrowedRoots ++ [
    "    let out = unsafe { " ++ invoke ++ " };"] ++
    (if m.fpEnvironment then ["    assert!(out.admitted, \"unsupported native floating-point environment\");"] else []) ++ ["    " ++ convert, "}", "}", "pub use self::binding::evaluate;"])
  return {code, signature := signature symbol, typedHeader := some publicHeader, rustBinding := some binding}

end Vive.Core.Native.BorrowedABI
