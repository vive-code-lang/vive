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

private def tuple (items : List String) : String := match items with
  | [item] => item
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

private def view (t : Ty) : Bool := t.isMemoryView || t == .owner || t == .host .text

private def rustType : Ty → String
  | .boolean => "bool"
  | .host h => Rust.ty h
  | .owner | .span => "&'call [u64]"
  | .bytes => "&'call [u8]"
  | .mutbytes => "&'call mut [u8]"
  | _ => "u64"

private def rawType : Ty → String
  | .host (.record _) => "*const u8"
  | .host _ => "RawSlice"
  | .boolean => "bool"
  | _ => "u64"

private def encode (value : String) : Ty → String
  | .host (.record _) => value ++ " as *const _ as *const u8"
  | .host _ => "RawSlice { data: " ++ value ++ ".as_ptr().cast(), len: " ++ value ++ ".len() }"
  | _ => value

private def table (schema : List Record) (comparesText : Bool) (concrete : Option String) (symbol : String) : String := Id.run do
  let mut fields := ["short_text: bool,", "text_at: unsafe extern \"C-unwind\" fn(*const u8, usize) -> RawSlice,"]
  let mut entries := [if comparesText && !schema.isEmpty then "short_text: H::INLINE_TEXT," else "short_text: false,", "text_at: text_at,"]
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
      let output := rawType f.ty
      fields := fields ++ [key ++ ": unsafe extern \"C-unwind\" fn(*const u8) -> " ++ output ++ ","]
      entries := entries ++ [key ++ ": " ++ key ++ "::<H>,"]
      methods := methods ++ ["unsafe extern \"C-unwind\" fn " ++ key ++ "<H: Host>(p: *const u8) -> " ++ output ++ " {",
        "    let value = H::" ++ Rust.accessor schema r.name f.name ++ "(unsafe { &*p.cast::<H::" ++ name ++ ">() });",
        "    " ++ encode "value" f.ty, "}"]
  if concrete.isSome then
    let symbol := Projection.adapterPrefix symbol
    let attr := fun key => "#[unsafe(export_name = \"" ++ symbol ++ "_" ++ key ++ "\")]"
    let policy := if comparesText then "<BoundHost as Host>::INLINE_TEXT" else "false"
    methods := methods ++ [attr "short_text", "static SHORT_TEXT: bool = " ++ policy ++ ";", attr "text_at", "unsafe extern \"C-unwind\" fn bound_text(p: *const u8, i: usize) -> RawSlice { unsafe { text_at(p, i) } }"]
    for r in schema do
      let width := Projection.stride schema r.name
      methods := methods ++ [attr width, "static " ++ width.toUpper ++ ": usize = core::mem::size_of::<<BoundHost as Host>::" ++ Rust.associated r.name ++ ">();"]
      for f in r.fields do
        let key := Projection.field schema r.name f.name
        methods := methods ++ [attr key, "unsafe extern \"C-unwind\" fn bound_" ++ key ++ "(p: *const u8) -> " ++ rawType f.ty ++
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
    let (ptr,asPtr) := if s.ty == .mutbytes then ("*mut ", ".as_mut_ptr()") else ("*const ", ".as_ptr()")
    return ([x ++ ": " ++ ptr ++ element, s!"n{i}: usize"], [x ++ asPtr ++ ".cast()", x ++ ".len()"])
  if s.ty matches .host (.record _) then return ([x ++ ": *const u8"],[encode x s.ty])
  return ([x ++ ": " ++ rustType s.ty], [x])

private def cArgument (layout : Layout) (projected : Bool) (s : Slot) (i : Nat) : List String × List String := Id.run do
  let x := "x" ++ toString i
  if s.ty matches .host (.record _) then
    return ([s!"const void *p{i}"], ["  vv_host_ref " ++ x ++ " = { " ++ s!"p{i}, api" ++ " };"])
  if view s.ty || (s.ty matches .host (.slice _)) then
    let ty := if s.ty == .owner || s.ty == .span then "const uint64_t" else
      if s.ty == .mutbytes then "uint8_t" else if s.ty matches .host (.slice _) then "const void" else "const uint8_t"
    let pointer := if s.ty == .owner then "(uint64_t *)" else ""
    let extra := if s.ty matches .host (.slice _) then ", api" else
      if s.ty == .host .text then (if projected then ", api->short_text" else ", false") else ""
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

def render (m : Module) (proc : CheckedProc) (symbol : String) (concrete : Option String := none) : Result HostABI.Wrapper := do
  let decl := proc.decl
  HostABI.checkSymbol symbol m.frames.runtime
  if m.graph.procs.any (·.decl.needsHost) then throw "a safe Rust binding cannot call a foreign provider"
  let outputs := (← decl.hostEntryResults true).filter fun (s,_) => decl.liveOnExit true s || decl.liveOnExit false s
  if decl.args.any (·.ty == .owner) then checkOwnerBorrows m.graph
  if m.frames.banked decl.name || m.faulty.contains decl.name then throw "Rust bindings require an ordinary return without scheduler banks or faults"
  let inputs := decl.args.zipIdx.filter (·.1.live)
  let kinds := m.graph.procs.flatMap fun q => q.decl.slots.map (·.ty)
  let projected := kinds.any fun t => t matches .host (.record _) | .host (.slice _)
  let schema := m.layout.hostViews
  if concrete.isSome && schema.isEmpty then throw "a concrete host binding needs a declared host record"
  let (foreigns, context) := if concrete.isSome then Projection.direct schema symbol else ([], [])
  let needsTable := projected && concrete.isNone
  let cs := inputs.map fun (s,i) => cArgument m.layout projected s i
  let rs := inputs.map fun (s,i) => rustArgument s i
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
  let signature := "struct " ++ resultName ++ " " ++ symbol ++ "(" ++ HostABI.cParameters params ++ ")"
  let code := String.intercalate "\n" (foreigns ++ ["struct " ++ resultName ++ " {", "  bool ok;"] ++ fields ++ ["};", signature ++ " {"] ++
    (if m.fpEnvironment then ["  if (!vv_ieee_admitted()) return (struct " ++ resultName ++ "){0};"] else []) ++
    context ++ cs.flatMap Prod.snd ++ locals ++ ["  if (" ++ target ++ ") return " ++ ret true ++ ";", "  return " ++ ret false ++ ";", "}"])
  let (returnType, convert) := rustResult outputs decl
  let generics := if schema.isEmpty || concrete.isSome then "'call" else "'call, H: Host"
  let resolve := fun (t : String) => if concrete.isSome then t.replace "H::" "<BoundHost as Host>::" else t
  let safe := inputs.map fun (s,i) => s!"x{i}: {resolve (rustType s.ty)}"
  let raw := (if needsTable then ["api: *const HostApi"] else []) ++ rs.flatMap Prod.fst
  let actual := (if needsTable then [if schema.isEmpty then "host_api()" else "host_api::<H>()"] else []) ++ rs.flatMap Prod.snd
  let comparesText := m.graph.procs.any fun q => q.code.any fun ins => ins matches .step (.host (.textEq ..)) ..
  let hostTrait := if schema.isEmpty then [] else
    [Rust.protocol schema comparesText] ++ (if comparesText then ["pub const INLINE_TEXT_BYTES: usize = 16;"] else [])
  let binding := String.intercalate "\n" (hostTrait ++ concrete.toList.map (fun name => "type BoundHost = " ++ name ++ ";") ++ ["#[allow(unsafe_code, non_snake_case, dead_code)]", "mod binding {", "#[allow(unused_imports)] use super::*;"] ++
    (if projected then [table schema comparesText concrete symbol] else []) ++ ["#[repr(C)]", "struct Output { ok: bool,"] ++
    (if m.fpEnvironment then ["admitted: bool,"] else []) ++ outputs.map (fun (s,i) => s!"f{i}: {rustType s.ty},") ++ ["}", "unsafe extern \"C-unwind\" {", s!"#[link_name = \"{symbol}\"]",
    "fn entry(" ++ joined raw ++ ") -> Output;", "}", "#[inline]",
    "pub fn evaluate<" ++ generics ++ ">(" ++ joined safe ++ ") -> " ++ returnType ++ (if concrete.isSome then "" else Rust.bounds schema) ++ " {",
    "    let out = unsafe { entry(" ++ joined actual ++ ") };"] ++
    (if m.fpEnvironment then ["    assert!(out.admitted, \"unsupported native floating-point environment\");"] else []) ++ ["    " ++ convert, "}", "}", "pub use self::binding::evaluate;"])
  return {code, rustBinding := some binding}

end Vive.Core.Native.BorrowedABI
