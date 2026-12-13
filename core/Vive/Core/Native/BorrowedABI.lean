-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BorrowedValues
import Vive.Core.Native.HostABI
import Vive.Core.SlotUse
import Vive.HostView.Rust.Adapter

/-! A synchronous native entry borrows caller storage for the duration of the call.
    The status selects which fields of its result are initialized. -/
namespace Vive.Core.Native.BorrowedABI
open HostView

structure Request where
  host : Option String := none
  members : List Member := []
  label : String → String := id

private def tuple (items : List String) : String := match items with
  | [item] => item
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

private def rustType : Ty → String
  | .integer d => d.storage.rep.spelling
  | .fp p => p.hostRep.spelling
  | .octet => "u8"
  | .boolean => "bool"
  | .host h => Rust.ty h
  | .owner | .span => "&'call [u64]"
  | .bytes | .packedBytes false _ => "&'call [u8]"
  | .mutbytes | .packedBytes true _ => "&'call mut [u8]"
  | _ => "u64"

/-- One physical parameter shared by the two FFI declarations and the call. -/
private structure Parameter where
  c : String
  rust : String
  actual : String

private structure Argument where
  params : List Parameter
  cInit : List String := []
  rustInit : List String := []

private def argument (layout : Layout) (roots : List (String × String)) (s : Slot) (i : Nat) : Argument := Id.run do
  let x := s!"x{i}"
  if s.hostEdit then
    return { params := [⟨layout.ctype s.ty ++ " *" ++ x, x ++ ": *mut " ++ rustType s.ty, x⟩] }
  let length : String → Parameter := fun value => ⟨s!"size_t n{i}", s!"n{i}: usize", value⟩
  if let .host (.record name) := s.ty then
    if let some key := roots.lookup name then
      let root := s!"view{i}"
      return {
        params := [⟨s!"const void *p{i}", s!"p{i}: *const u8", root ++ ".data"⟩, length (root ++ ".len")]
        cInit := ["  const vv_slice " ++ root ++ " = {" ++ s!"p{i}, n{i}" ++ "};",
          "  vv_host_ref " ++ x ++ " = {&" ++ root ++ ", api};"]
        rustInit := [s!"    let {root} = member_{key}({x});"] }
    return {
      params := [⟨s!"const void *p{i}", x ++ ": *const u8", Rust.encode x s.ty⟩]
      cInit := ["  vv_host_ref " ++ x ++ " = { " ++ s!"p{i}, api" ++ " };"] }
  if s.ty.isMemoryView || s.ty == .owner || s.ty.isHostBorrow then
    let hostSlice := s.ty matches .host (.slice _)
    let (c, rust, access) :=
      if s.ty == .owner || s.ty == .span then ("const uint64_t", "*const u64", ".as_ptr()")
      else if s.ty.byteCarrier == .mutbytes then ("uint8_t", "*mut u8", ".as_mut_ptr()")
      else (if hostSlice then "const void" else "const uint8_t", "*const u8", ".as_ptr()")
    let cast := if s.ty == .owner then "(uint64_t *)" else ""
    let extra := if hostSlice then ", api" else ""
    return {
      params := [⟨s!"{c} *p{i}", x ++ ": " ++ rust, x ++ access ++ ".cast()"⟩, length (x ++ ".len()")]
      cInit := ["  " ++ layout.ctype s.ty ++ " " ++ x ++ " = {" ++ cast ++ s!"p{i}, n{i}" ++ extra ++ "};"] }
  return { params := [⟨layout.ctype s.ty ++ " " ++ x, x ++ ": " ++ rustType s.ty, x⟩] }

private def rustResult (payload : Values) (outputs : HostResults) : String × String := Id.run do
  let types := fun (xs : List (Slot × Nat)) => xs.map fun (s, _) => payload.ty s.ty
  let values := fun (xs : List (Slot × Nat)) => xs.map fun (_, i) => s!"out.f{i}"
  let yes := outputs.yes
  let no := outputs.no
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
private def entryViews (layout : Layout) (decl : Proc) (records : List Rust.RecordAccess) : List (String × String) :=
  records.filterMap fun r => do
    let [f] := r.fields | none
    let .host (.slice (.record _)) := f.ty | none
    guard f.member.isSome
    let ty := Ty.host (.record r.name)
    guard (decl.args.any (fun s => s.live && s.ty == ty))
    guard (!layout.types.contains (.host (.slice (.record r.name))))
    guard (!layout.hostViews.any (fun parent => parent.fields.any (fun slot => slot.ty == ty || slot.ty == .host (.slice (.record r.name)))))
    return (r.name, f.key)

def region (prefix_ : List String) (target ty yes no : String) : Mask.Region where
  prepare := "  bool ok;" :: prefix_
  invoke := "  ok = " ++ target ++ ";"
  publish := ["  " ++ ty ++ " reply = ok ? " ++ yes ++ " : " ++ no ++ ";"]

def finish (protect : Bool) (prefix_ : List String) (target ty yes no : String) :=
  if protect then Mask.render (Mask.parent ("(" ++ ty ++ "){0}") "reply" (region prefix_ target ty yes no))
  else String.intercalate "\n" (prefix_ ++ ["  if (" ++ target ++ ") return " ++ yes ++ ";","  return " ++ no ++ ";"])

private structure ReturnPlan where
  outputs : HostResults
  values : Values

private def checkedOutputs (m : Module) (proc : CheckedProc) (request : Request) : Result ReturnPlan := do
  let decl := proc.decl
  if !m.layout.allocators.isEmpty || m.graph.procs.any (·.decl.needsHost) then throw "a safe Rust binding cannot call a foreign provider"
  let hasObjects := decl.args.any fun a => !a.live && (a.ty matches .named .. | .array ..)
  let vacant ← decl.hostEntryResults (borrowOwner := true) (objects := hasObjects)
  if hasObjects && decl.args.any (fun s => s.live &&
      !(s.ty.isScalar || s.ty.isHostBorrow || s.ty.isMemoryView || s.ty == .owner)) then
    throw "a safe Rust binding needs scalar or borrowed inputs"
  if decl.args.any (·.ty == .owner) then checkOwnerBorrows m.graph
  if m.frames.banked decl.name || m.faulty.contains decl.name then throw "Rust bindings require an ordinary return without scheduler banks or faults"
  if request.host.isSome && m.layout.hostViews.isEmpty then throw "a concrete host binding needs a declared host record"
  Member.validate request.members m.graph.records request.label
  let outputs := decl.hostResults vacant
  return ⟨outputs, ← Values.prepare m.graph m.layout outputs request.label⟩

def render (m : Module) (proc : CheckedProc) (symbol : String) (request : Request := {})
    (protect := Mask.required m.graph) : Result HostABI.Wrapper := do
  let concrete := request.host
  let decl := proc.decl
  let plan ← checkedOutputs m proc request
  let outputs := plan.outputs
  let values := plan.values
  let inputs := decl.args.zipIdx.filter (·.1.live)
  let projected := m.layout.types.any fun t => t matches .host (.record _) | .host (.slice _)
  let schema := m.layout.hostViews
  let host := Rust.bindings schema request.members request.label
  let rootViews := entryViews m.layout decl host.records
  let shapes := host.shapes
  let (foreigns, context) := if concrete.isSome then Rust.Adapter.direct host symbol rootViews else ([], [])
  let needsTable := projected && concrete.isNone
  let args := inputs.map fun (s,i) => argument m.layout rootViews s i
  let api : List Parameter := if needsTable then
    [⟨"const struct vv_host_api *api", "api: *const HostApi", if schema.isEmpty then "host_api()" else "host_api::<H>()"⟩]
    else []
  let params := api ++ args.flatMap (·.params)
  let joined := String.intercalate ", "
  let resultName := symbol ++ "_result"
  let invalid := inputs.flatMap fun (s,i) => match s.ty with
    | .integer d => Integer.invalid d.storage (Object.inputValue s i)
    | _ => []
  -- Preflight has no worker payload to return on a nonempty refusal.
  let checkAdmission := m.entryFP || (!outputs.no.isEmpty && (protect || !invalid.isEmpty))
  let fields := fun (l : Layout) => (if checkAdmission then ["  bool admitted;"] else []) ++
    outputs.fields.map fun (s,i) => s!"  {l.ctype s.ty} f{i};"
  let ret := fun ok =>
    let members := (if ok then outputs.yes else outputs.no).map fun (_,i) => s!".f{i} = x{i}"
    "(struct " ++ resultName ++ "){ " ++ joined ((".ok = " ++ toString ok) :: (if checkAdmission then [".admitted = true"] else []) ++ members) ++ " }"
  -- An edit arrives by address. Every fresh slot is local inline storage,
  -- including ordinary products whose C status API uses an opaque carrier.
  let target := HostABI.workerInvocation m decl.name [] decl.args.zipIdx Prod.snd fun (s,i) byValue =>
    let x := s!"x{i}"
    if s.hostEdit != byValue then x else if byValue then "*" ++ x else "&" ++ x
  let locals := (vacantParams decl.args.zipIdx).map fun (s,i) => s!"  {m.layout.ctype s.ty} x{i};"
  let shapedName := Rust.Adapter.symbolPrefix symbol ++ "_layout"
  let comparesText := !schema.isEmpty && m.graph.procs.any fun q => q.code.any fun ins => ins matches .step (.host (.textEq ..)) ..
  -- Each entry supplies a constant projection table. Inline this call so Clang can
  -- substitute its getters throughout the worker even when several entries share it.
  let signature := fun name => "struct " ++ resultName ++ " " ++ name ++ "(" ++ HostABI.cParameters (params.map (·.c)) ++ ")"
  let inlineCall := if shapes.isEmpty then [] else ["#if defined(__clang__)", "  [[clang::always_inline]]", "#endif"]
  let end_ := finish protect inlineCall target ("struct " ++ resultName) (ret true) (ret false)
  let wrapper := fun name useShape =>
    [(if useShape then "__attribute__((visibility(\"hidden\"))) " else "") ++ signature name ++ " {"] ++
    (if shapes.isEmpty then [] else ["  const bool shaped = " ++ toString useShape ++ ";"]) ++
    (if m.entryFP then ["  if (!vv_ieee_admitted()) return (struct " ++ resultName ++ "){0};"] else []) ++
    (invalid.map fun test => "  if (" ++ test ++ ") return (struct " ++ resultName ++ "){0};") ++
    context ++ args.flatMap (·.cInit) ++ locals ++
    [end_, "}"]
  let resultType := HostABI.resultType symbol (fields m.layout)
  let code := String.intercalate "\n" (foreigns ++ [resultType] ++
    wrapper symbol false ++ (if shapes.isEmpty then [] else wrapper shapedName true))
  let declaration := signature symbol ++ ";"
  let publicTypes := if values.c.isEmpty then resultType else
    String.join (values.c.map (· ++ "\n")) ++
      HostABI.resultType symbol (fields {m.layout with namePrefix := "vv_", separate := true})
  let publicHeader := HostABI.hostHeaderStart symbol ++ HostABI.resultIncludes ++
    (if needsTable then "struct vv_host_api;\n" else "") ++
    publicTypes ++ HostABI.cLinkage declaration ++ "#endif\n"
  let (returnType, convert) := rustResult values outputs
  let generics := if schema.isEmpty || concrete.isSome then "'call" else "'call, H: Host"
  let resolve := fun (t : String) => if concrete.isSome then t.replace "H::" "<BoundHost as Host>::" else t
  let safe := inputs.map fun (s,i) =>
    s!"x{i}: " ++ (if s.hostEdit then "&'call mut " else "") ++ resolve (rustType (Rust.labelType request.label s.ty))
  let raw := joined (params.map (·.rust))
  let actual := joined (params.map (·.actual))
  let hostTrait := if schema.isEmpty then [] else
    [Rust.protocol host.records comparesText] ++ (if comparesText then ["pub const INLINE_TEXT_BYTES: usize = 16;"] else [])
  let tags := host.members.filterMap fun (key,member) => member.variant.map fun v =>
    "#[allow(non_camel_case_types)] type " ++ Rust.tagType key ++ " = " ++ v.type ++ ";"
  let mirrors := shapes.flatMap fun shape =>
    ["#[repr(C)] struct " ++ shape.tag ++ " {"] ++ (shape.columns.map fun col => col.key ++ ": " ++ col.rustType ++ ",") ++ ["}"]
  let matchesLayout := shapes.flatMap fun shape =>
    let actual := "<BoundHost as Host>::" ++ Rust.associated shape.record
    ["core::mem::size_of::<" ++ actual ++ ">() == core::mem::size_of::<" ++ shape.tag ++ ">()"] ++
    (shape.columns.map fun col => "core::mem::offset_of!(" ++ actual ++ ", " ++ col.source.path ++ ") == core::mem::offset_of!(" ++ shape.tag ++ ", " ++ col.key ++ ")")
  let call := fun name => name ++ "(" ++ actual ++ ")"
  let invoke := if shapes.isEmpty then call "entry" else
    "if MATCHES_LAYOUT { " ++ call "entry_layout" ++ " } else { " ++ call "entry" ++ " }"
  let rejection := if m.entryFP && invalid.isEmpty && !protect then "unsupported native floating-point environment"
    else "Vive rejected the host call before entering the worker"
  let binding := String.intercalate "\n" (values.rust ++ hostTrait ++ tags ++ concrete.toList.map (fun name => "type BoundHost = " ++ name ++ ";") ++ ["#[allow(unsafe_code, non_snake_case, dead_code)]", "mod binding {", "#[allow(unused_imports)] use super::*;"] ++
    (if host.members.isEmpty then [] else ["extern crate alloc;"]) ++ (if projected then [Rust.Adapter.table host concrete.isSome symbol] else []) ++ mirrors ++
    (if shapes.isEmpty then [] else ["const MATCHES_LAYOUT: bool = " ++ String.intercalate " &&\n    " matchesLayout ++ ";"]) ++ ["#[repr(C)]", "struct Output { ok: bool,"] ++
    (if checkAdmission then ["admitted: bool,"] else []) ++ outputs.fields.map (fun (s,i) => s!"f{i}: {values.ty s.ty},") ++ ["}", "unsafe extern \"C-unwind\" {", s!"#[link_name = \"{symbol}\"]",
    "fn entry(" ++ raw ++ ") -> Output;"] ++
    (if shapes.isEmpty then [] else [s!"#[link_name = \"{shapedName}\"]", "fn entry_layout(" ++ raw ++ ") -> Output;"]) ++
    ["}", "#[inline]",
    "pub fn evaluate<" ++ generics ++ ">(" ++ joined safe ++ ") -> " ++ returnType ++ (if concrete.isSome then "" else Rust.bounds host.records) ++ " {"] ++ args.flatMap (·.rustInit) ++ [
    "    let out = unsafe { " ++ invoke ++ " };"] ++
    (if checkAdmission then [s!"    assert!(out.admitted, \"{rejection}\");"] else []) ++ ["    " ++ convert, "}", "}", "pub use self::binding::evaluate;"])
  return {code, signature := signature symbol, typedHeader := some publicHeader, rustBinding := some binding}

end Vive.Core.Native.BorrowedABI
