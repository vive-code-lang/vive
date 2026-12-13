-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BorrowedValues
import Vive.Core.Native.HostABI
import Vive.Core.Native.RustBindings
import Vive.Analysis.Reachable.Fold
import Vive.Core.ScalarInputs.Forwarding
import Vive.HostView.Rust.Adapter

/-! A synchronous native entry borrows caller storage for the duration of the call.
    The status selects which fields of its result are initialized. -/
namespace Vive.Core.Native.BorrowedABI
open HostView

structure Projection where
  host : Option String := none
  members : List Member := []
  label : String → String := id

private def tuple (items : List String) : String := match items with
  | [item] => item
  | xs => "(" ++ String.intercalate ", " xs ++ ")"

private structure Argument extends RustBindings.Argument where
  c : Layout → List String
  cInit : List String := []
  rustInit : List String := []

/-- Application records cross through their projection table. Inline values
    and borrowed memory share the ordinary C and Rust parameter printers. -/
private def argument (layout : Layout) (values : Values) (roots : List (String × String))
    (label : String → String) (scope : String) (s : Slot) (i : Nat) : Argument := Id.run do
  let x := s!"x{i}"
  if let .host h := Rust.labelType label s.ty then
    let parameter := x ++ ": " ++ Rust.ty h
    let c := fun (_ : Layout) => [s!"const void *p{i}", s!"size_t n{i}"]
    let foreign := [s!"p{i}: *const u8", s!"n{i}: usize"]
    if let .host (.record name) := s.ty then
      if let some key := roots.lookup name then
        let root := s!"view{i}"
        return { parameter, c, foreign, actual := [root ++ ".data", root ++ ".len"]
                 cInit := ["  const vv_slice " ++ root ++ " = {" ++ s!"p{i}, n{i}" ++ "};",
                           "  vv_host_ref " ++ x ++ " = {&" ++ root ++ ", api};"]
                 rustInit := [s!"    let {root} = member_{key}({x});"] }
      return { parameter, c := fun _ => [s!"const void *p{i}"],
               foreign := [s!"p{i}: *const u8"], actual := [Rust.encode x s.ty],
               cInit := ["  vv_host_ref " ++ x ++ " = { " ++ s!"p{i}, api" ++ " };"] }
    if h matches .slice _ then
      return { parameter, c, foreign, actual := [x ++ ".as_ptr().cast()", x ++ ".len()"],
               cInit := ["  " ++ layout.ctype s.ty ++ " " ++ x ++ " = {" ++ s!"p{i}, n{i}, api" ++ "};"] }
  let input := HostABI.Input.ofSlot s i
  let cInit := if HostABI.hasDescriptor s.ty || s.ty == .owner then [HostABI.descriptor layout s.ty i] else []
  let rust := if s.ty == .slice .bytes then RustBindings.view scope i "Bytes<'_>" false
    else RustBindings.argument values.ty scope input
  return { toArgument := rust, c := fun l => (input.direct l).c, cInit }

/-- A Rust slice has no specified C layout. Keep the exact vv_bytes order
    and bind the private fields to the lifetime of the original octets. -/
private def byteRow :=
"#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Bytes<'a> { data: *const u8, len: usize, borrow: core::marker::PhantomData<&'a [u8]> }
impl<'a> Bytes<'a> {
    pub fn new(row: &'a [u8]) -> Self {
        Self { data: row.as_ptr(), len: row.len(), borrow: core::marker::PhantomData }
    }
    pub fn as_slice(&self) -> &'a [u8] {
        unsafe { core::slice::from_raw_parts(self.data, self.len) }
    }
}"

private def resultScope (i : Nat) := s!"'r{i}"

/-- Decode only a selected field. Empty native windows may contain a null
    or unaligned pointer, which Rust cannot use even for a zero-length slice. -/
private def field (v : Values) (s : Slot) (i : Nat) : String × String := Id.run do
  let x := s!"out.f{i}"
  if !s.ty.isLoan then return (v.ty s.ty, x)
  let w := s.ty.isExclusiveView
  let ref := RustBindings.reference (resultScope i) w
  let t := if s.ty == .slice .bytes then "Bytes<" ++ resultScope i ++ ">" else v.ty (inlineType s.ty)
  if s.ty matches .ref _ then return (ref ++ t, "unsafe { &*" ++ x ++ " }")
  let call := if w then "from_raw_parts_mut" else "from_raw_parts"
  let ptr := x ++ ".data" ++ (if w then ".cast_mut()" else "") ++ ".cast()"
  return (ref ++ "[" ++ t ++ "]",
    "if " ++ x ++ ".len == 0 { " ++ RustBindings.reference "" w ++ "[] } else { unsafe { core::slice::" ++ call ++ "(" ++ ptr ++ ", " ++ x ++ ".len) } }")

private def rustResult (payload : Values) (outputs : HostResults) : String × String := Id.run do
  let fields := fun (xs : List (Slot × Nat)) => (xs.map fun (s,i) => field payload s i).unzip
  let (types,values) := fields outputs.yes
  if outputs.no.isEmpty then return ("Option<" ++ tuple types ++ ">", "if out.ok { Some(" ++ tuple values ++ ") } else { None }")
  let (errors,refusal) := fields outputs.no
  return ("Result<" ++ tuple types ++ ", " ++ tuple errors ++ ">",
    "if out.ok { Ok(" ++ tuple values ++ ") } else { Err(" ++ tuple refusal ++ ") }")

abbrev OwnerUses := Result (List ScalarInputs.Formal)

private def unretained : OwnerUses := .error "a borrowed word owner must be retained on both exits"

/-- Calls introduce obligations at the corresponding formal positions.
    Of the other operands, only a length or load source can be lent. -/
def ownerStep (uses : Array OwnerUses) (ins : Instr) : Array OwnerUses :=
  match ins with
  | .step (.call name _ args _) .. =>
    Analysis.Indexed.foldl args uses fun uses j i =>
      uses.modify i (·.map ((name,j) :: ·))
  | .step op .. =>
    let reject := fun (u : OwnerUses) => u.bind fun _ => .error "a shared word slice cannot lend a writable owner"
    if op.implicitFrame then uses.map reject
    else
      let read := match op with | .len _ v | .load _ v _ => some v | _ => none
      SlotUse.fold op uses fun uses _ i => if read == some i then uses else uses.modify i reject
  | _ => uses

/-- Inspect a worker once even if it receives several word slices. -/
def ownerUses (q : CheckedProc) : Array OwnerUses :=
  let d := q.decl
  let start := d.withExitMasks d.args.length fun yes no =>
    d.args.toArray.map fun s =>
      if s.ty == .owner && s.live && yes s.name && no s.name then .ok []
      else unretained
  q.code.foldl ownerStep start

def checkOwnerBorrows (graph : Checked) (d : Proc) : Result Unit := do
  let roots := Analysis.Indexed.filterMap d.args fun i s =>
    if s.ty == .owner then some (d.name, i) else none
  let uses := graph.indexByName fun q => Thunk.mk fun _ => ownerUses q
  let next := fun ((name,i) : ScalarInputs.Formal) =>
    (uses[name]?.bind fun row => row.get[i]?).getD unretained
  discard <| Analysis.Reachable.extendFromRoots roots next {}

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

structure ReturnPlan where
  outputs : HostResults
  values : Values
  layouts : List Object.Declaration
  lenders : HostABI.Lenders

def checkedOutputs (m : Module) (proc : CheckedProc) (request : Projection) : Result ReturnPlan := do
  let decl := proc.decl
  if !m.layout.allocators.isEmpty || m.graph.procs.any (·.decl.needsHost) then throw "a safe Rust binding cannot call a foreign provider"
  HostABI.checkEdits m proc
  let vacant ← decl.hostEntryResults (borrowOwner := true) (objects := true)
  let inputs := decl.args.filterMap fun s => if s.live then inlineValue? s.ty else none
  if decl.args.any (·.ty == .owner) then checkOwnerBorrows m.graph decl
  if m.frames.banked decl.name || m.faulty.contains decl.name then throw "Rust bindings require an ordinary return without scheduler banks or faults"
  if request.host.isSome && m.layout.hostViews.isEmpty then throw "a concrete host binding needs a declared host record"
  Member.validate request.members m.graph.records request.label
  let outputs := decl.hostResults vacant fun t => t.isScalar || (t matches .named .. | .array ..)
  let mut lenders : HostABI.Lenders := {}
  if outputs.fields.any (·.1.ty.isLoan) then
    lenders ← HostABI.checkLenders m.graph.records decl {} (safeRust := true)
  let roots := outputs.fields.filterMap fun (s,_) => inlineValue? s.ty
  let (types,values) ← Values.prepare m.graph inputs roots
  let layouts ← Object.hostDeclarations m.graph m.layout types false
  return ⟨outputs, values request.label, layouts, lenders⟩

def render (m : Module) (proc : CheckedProc) (symbol : String) (request : Projection := {})
    (protect := Mask.required m.graph) : Result HostABI.Wrapper := do
  let concrete := request.host
  let decl := proc.decl
  let plan ← checkedOutputs m proc request
  let outputs := plan.outputs
  let values := plan.values
  let inputs := decl.args.zipIdx.filter (·.1.live)
  let rows := decl.args.any (·.ty == .slice .bytes)
  let projected := m.layout.types.any fun t => t matches .host (.record _) | .host (.slice _)
  let schema := m.layout.hostViews
  let host := Rust.bindings schema request.members request.label
  let rootViews := entryViews m.layout decl host.records
  let shapes := host.shapes
  let (foreigns, context) := if concrete.isSome then Rust.Adapter.direct host symbol rootViews else ([], [])
  let needsTable := projected && concrete.isNone
  let inputScope := fun i => if plan.lenders.contains i then s!"'x{i}" else ""
  let args := inputs.map fun (s,i) => argument m.layout values rootViews request.label (inputScope i) s i
  let params := if needsTable then
      let api : Argument := {
        parameter := "", foreign := ["api: *const HostApi"]
        actual := [if schema.isEmpty then "host_api()" else "host_api::<H>()"]
        c := fun _ => ["const struct vv_host_api *api"] }
      api :: args
    else args
  let joined := String.intercalate ", "
  let resultName := symbol ++ "_result"
  let reject := "return (struct " ++ resultName ++ "){0};"
  let invalid := (inputs.flatMapM fun (s,i) => Object.inputChecks m.layout m.graph s i reject true).run' {}
  -- Preflight has no worker payload to return on a nonempty refusal.
  let checkAdmission := m.entryFP || (!outputs.no.isEmpty && (protect || !invalid.isEmpty))
  let fields := fun (l : Layout) => (if checkAdmission then ["  bool admitted;"] else []) ++
    outputs.fields.map fun (s,i) => s!"  {HostABI.resultCarrier l s.ty} f{i};"
  let ret := fun ok =>
    let members := (if ok then outputs.yes else outputs.no).map fun (_,i) => s!".f{i} = x{i}"
    "(struct " ++ resultName ++ "){ " ++ joined ((".ok = " ++ toString ok) :: (if checkAdmission then [".admitted = true"] else []) ++ members) ++ " }"
  -- An edit arrives by address. Every fresh slot is local inline storage,
  -- including ordinary products whose C status API uses an opaque carrier.
  let target := HostABI.workerInvocation m decl.name [] decl.args.zipIdx Prod.snd fun (s,i) byValue =>
    let x := s!"x{i}"
    if s.hostEdit != byValue then x else if byValue then "*" ++ x else "&" ++ x
  let vacant := vacantParams decl.args.zipIdx
  let locals := vacant.map fun (s,i) => s!"  {m.layout.ctype s.ty} x{i};"
  let shapedName := Rust.Adapter.symbolPrefix symbol ++ "_layout"
  let comparesText := !schema.isEmpty && m.graph.procs.any fun q => q.code.any fun ins => ins matches .step (.host (.textEq ..)) ..
  -- Each entry supplies a constant projection table. Inline this call so Clang can
  -- substitute its getters throughout the worker even when several entries share it.
  let signature := fun l name => "struct " ++ resultName ++ " " ++ name ++ "(" ++ HostABI.cParameters (params.flatMap (·.c l)) ++ ")"
  let inlineCall := if shapes.isEmpty then [] else ["#if defined(__clang__)", "  [[clang::always_inline]]", "#endif"]
  let end_ := finish protect inlineCall target ("struct " ++ resultName) (ret true) (ret false)
  let wrapper := fun name useShape =>
    [(if useShape then "__attribute__((visibility(\"hidden\"))) " else "") ++ signature m.layout name ++ " {"] ++
    (if shapes.isEmpty then [] else ["  const bool shaped = " ++ toString useShape ++ ";"]) ++
    (if m.entryFP then ["  if (!vv_ieee_admitted()) " ++ reject] else []) ++
    (invalid.map ("  " ++ ·)) ++
    context ++ args.flatMap (·.cInit) ++ locals ++
    [end_, "}"]
  let resultType := HostABI.resultType symbol (fields m.layout)
  let code := String.intercalate "\n" (foreigns ++ [resultType] ++
    wrapper symbol false ++ (if shapes.isEmpty then [] else wrapper shapedName true))
  let publicLayout := {m.layout with namePrefix := "vv_", separate := true}
  let declaration := signature publicLayout symbol ++ ";"
  let publicTypes := if plan.layouts.isEmpty then resultType else
    String.join (plan.layouts.map (·.text ++ "\n")) ++
      HostABI.resultType symbol (fields publicLayout)
  let publicHeader := HostABI.hostHeaderStart symbol ++ HostABI.resultIncludes ++
    (if rows || !plan.lenders.isEmpty then HostABI.hostInclude ++ "\n" else "") ++
    (if needsTable then "struct vv_host_api;\n" else "") ++
    publicTypes ++ HostABI.cLinkage declaration ++ "#endif\n"
  let (returnType, convert) := rustResult values outputs
  let scopes := if plan.lenders.isEmpty then [] else
    (vacant.filterMap fun (s,i) => if s.ty.isLoan then some (resultScope i) else none) ++
    (inputs.filterMap fun (_,i) => plan.lenders[i]?.map fun results =>
      inputScope i ++ ": " ++ String.intercalate " + " (results.map resultScope))
  let generics := joined (["'call"] ++ scopes ++ (if schema.isEmpty || concrete.isSome then [] else ["H: Host"]))
  let resolve := fun (t : String) => if concrete.isSome then t.replace "H::" "<BoundHost as Host>::" else t
  let safe := args.map fun a => resolve a.parameter
  let raw := joined (params.flatMap (·.foreign))
  let actual := joined (params.flatMap (·.actual))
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
    (if host.members.isEmpty then [] else ["extern crate alloc;"]) ++
    (if rows then [byteRow] else []) ++
    (if projected then [Rust.Adapter.table host concrete.isSome symbol] else if plan.lenders.isEmpty then [] else [Rust.rawSlice false]) ++ mirrors ++
    (if shapes.isEmpty then [] else ["const MATCHES_LAYOUT: bool = " ++ String.intercalate " &&\n    " matchesLayout ++ ";"]) ++ ["#[repr(C)]", "struct Output { ok: bool,"] ++
    (if checkAdmission then ["admitted: bool,"] else []) ++ outputs.fields.map (fun (s,i) => s!"f{i}: {Rust.rawResult values.ty s.ty},") ++ ["}", "unsafe extern \"C-unwind\" {", s!"#[link_name = \"{symbol}\"]",
    "fn entry(" ++ raw ++ ") -> Output;"] ++
    (if shapes.isEmpty then [] else [s!"#[link_name = \"{shapedName}\"]", "fn entry_layout(" ++ raw ++ ") -> Output;"]) ++
    ["}", "#[inline]",
    "pub fn evaluate<" ++ generics ++ ">(" ++ joined safe ++ ") -> " ++ returnType ++ (if concrete.isSome then "" else Rust.bounds host.records) ++ " {"] ++ args.flatMap (·.rustInit) ++ [
    "    let out = unsafe { " ++ invoke ++ " };"] ++
    (if checkAdmission then [s!"    assert!(out.admitted, \"{rejection}\");"] else []) ++ ["    " ++ convert, "}", "}", "pub use self::binding::evaluate;"] ++
    (if rows then ["pub use self::binding::Bytes;"] else []))
  return {code, signature := signature m.layout symbol, typedHeader := some publicHeader, rustBinding := some binding}

end Vive.Core.Native.BorrowedABI
