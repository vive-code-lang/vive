-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.C.Objects.Form
import Vive.Core.CLayout.Types
import Vive.Core.IR.ObjectQueries

/-! Host entries and method tables use the same C handles and C++ owners. -/
namespace Vive.Core.Native.HostABI

def hostInclude := "#include \"vive_abi.h\""

def cppSpans := "#if defined(VIVE_CPP_SPANS) && defined(__cplusplus) && __cplusplus >= 202002L"

def wrappedDeclarations (aliases : List String) : String :=
  cppSpans ++ "\n" ++
   "extern \"C++\" {\n#include \"vive_borrowed.h\"\n" ++ String.intercalate "\n" aliases ++ "\n}\n#endif"

def floatWidth : Ty → Nat
  | .fp .binary32 => 32
  | .fp .binary64 => 64
  | _ => 0

def nativeType (width : Nat) (abi : String) : String :=
  match width with
  | 32 => "float" | 64 => "double" | _ => abi

/-- Identical C words can carry different floating fields. Comparing the C++
    roles outside the specialization guard also catches conflicting headers. -/
def recordProjection (name : String) (fields : List C.Objects.Declarations.Field)
    (widths : List Nat) : Option String := do
  let signature (params : String) := "namespace vive::borrowed::detail { using vv_fields_" ++
    name ++ " = void(" ++ params ++ "); }"
  if widths.all (· == 0) then
    unless fields.any (fun f => f.type_ == "uint32_t" || f.type_ == "uint64_t") do failure
    return cppSpans ++ "\n" ++ signature "" ++ "\n#endif"
  let members := fields.zipWith (fun field width =>
    s!"  {nativeType width field.type_} {field.name};") widths
  let values := fields.map fun f => s!"      VV_RECORD_FIELD({f.name}),"
  let params := String.intercalate "," (widths.map fun width => nativeType width "int")
  let guard_ := "VV_NATIVE_" ++ name
  return wrappedDeclarations <|
    [signature params, "#ifndef " ++ guard_, "#define " ++ guard_, "namespace vive::borrowed {",
     s!"template<> struct native<::{name}> " ++ "{"] ++ members ++
    ["};", s!"template<> struct detail::record_projection<::{name}> " ++ "{",
     "  template<class To, class From> static To convert(const From& src) noexcept {",
     "    return {"] ++ values ++ ["    };", "  }", "};", "}", "#endif"]

def isState (ty : Ty) := Foreign.isStore ty.referent

namespace Snapshot

-- Inline the spellings so declarations can share the same nominal label.
def label (t : Ty) := Naming.exposed (Naming.typeLabel t)
@[inline] def carrier (t : Ty) (owned : Bool) :=
  (if owned then "vv_owned_" else "vv_snapshot_") ++ label t

@[inline] def reader (t : Ty) := "vv_read_" ++ label t
@[inline] def cppReader (t : Ty) := s!"::vive::value_ref<{carrier t true}, {reader t}>"
def reads (owned : Std.HashSet Ty) (s : Slot) :=
  (s.ty matches .ref _) && owned.contains s.ty.referent

/-- A package can lend an interior value without a host-owned carrier.
    Its domain is the imported disposer cell or a stable local cell. -/
def readerDomain (l : Layout) (t : Ty) (name : String) : String × List String :=
  match l.importedDrop? t with
  | some field => (field, [])
  | none => (name, [s!"  static void (*const {name})({l.ctype t} *) = {l.dropName t};"])

/-- An established range proves the two addresses. The disposer itself
    can change between calls, even if a bound address hasn't moved. -/
def wrongDomain (l : Layout) (t : Ty) (x : String) :=
  s!"*{x}.domain != {l.dropName t}"

def refusedReader (l : Layout) (t : Ty) (x : String) :=
  s!"!{x}.value || !{x}.domain || {wrongDomain l t x}"

@[inline] def cppType (t : Ty) (owned : Bool) :=
  let kind := if owned then "value_owner" else "snapshot"
  s!"::vive::{kind}<{carrier t owned}>"

def aliasDecl (t : Ty) (owned : Bool) :=
  s!"using vv_val_{label t} = {cppType t owned};" ++
  if owned then s!"\nusing vv_ref_{label t} = {cppReader t};" else ""

@[inline] def loan (t : Ty) := "vv_value_" ++ label t ++ "_loan"

@[inline] private def borrow (t : Ty) := "vv_borrow_" ++ label t
private def operations := ["bind", "open", "close"]

private def symbols (l : Layout) (t : Ty) (mobile : Bool) :=
  (t :: l.aliasTypes t).flatMap fun name =>
    carrier name mobile :: if !mobile then [] else
      let handle := loan name
      [reader name, borrow name, handle] ++ operations.map (fun op => handle ++ "_" ++ op)

private def forwardTags (edit : Bool) := if edit then [loan] else [(carrier · true), reader]

/-- A method can mention a reader or loan without any exported
    constructor for its referent. Keep the canonical struct tag. -/
def forward (l : Layout) (t : Ty) (edit : Bool) : String :=
  String.intercalate "\n" <| (forwardTags edit).flatMap fun tag =>
    let actual := tag t
    s!"struct {actual};" :: (l.aliasTypes t).map fun name => s!"typedef struct {actual} {tag name};"

def state (l : Layout) (t : Ty) (owned : Bool) : String :=
  let name := carrier t owned
  let live := if owned then s!"void (*drop)({l.ctype t} *);" else "uint8_t ready;"
  let tag := if owned then name ++ " " else ""
  let key := "VV_DECL_" ++ name
  let helper := if owned then [
    s!"VV_OWNER_LOAN({loan t}, {name}, {l.ctype t})",
    s!"VV_READ_OWNER({reader t}, {borrow t}, {name}, {l.ctype t})"] else []
  String.intercalate "\n" <| [
    "#ifndef " ++ key, "#define " ++ key,
    "typedef struct " ++ tag ++ "{ " ++ l.ctype t ++ " value; " ++ live ++ " } " ++ name ++ ";"] ++
    helper ++ ["#endif",""]

private def publicAliases (t name : Ty) (owned : Bool) : List Object.Declaration := Id.run do
  let handle := Object.Declaration.typedef (carrier name owned) (carrier t owned)
  unless owned do return [handle]
  let helpers := [s!"typedef {loan t} {loan name};", s!"#define {borrow name} {borrow t}"] ++
    operations.map (fun op => s!"#define {loan name}_{op} {loan t}_{op}")
  return [handle, .typedef (reader name) (reader t) helpers]

/-- Method tables and ordinary roots use exactly the same carriers. -/
def carriers (l : Layout) (roots : List Ty) (owned : Ty → Bool) : List Object.Declaration :=
  roots.flatMap fun t =>
    let mobile := owned t
    let aliases := l.aliasTypes t
    let cpp := wrappedDeclarations ((t :: aliases).map (aliasDecl · mobile))
    .named (carrier t mobile) (state l t mobile) ::
      aliases.flatMap (publicAliases t · mobile) ++ [.named ("vv_val_" ++ label t) cpp]

end Snapshot

private def stateName (ty : Ty) :=
  if ty.referent matches .buf _ then "vv_buffer" else "vv_slot"

def stateCarrier (ty : Ty) := stateName ty ++ "_state"
def stateLoan (ty : Ty) := stateName ty ++ "_loan"

def bufferLabel (elem : Ty) := Naming.exposed (Naming.typeLabel elem)

def bufferOwner (elem : Ty) (visible : Bool) :=
  if visible then s!"::vive::buffer<{objectName elem}>" else "vv_buf_" ++ bufferLabel elem

def opaqueAlias (l : Layout) (elem : Ty) : String :=
  let tag := bufferLabel elem
  let owner := s!"using vv_buf_{tag} = ::vive::opaque_buffer<struct vv_resident_{tag}>;"
  String.intercalate "\n" <| owner ::
    (l.aliasTypes elem).map fun name => s!"using vv_buf_{bufferLabel name} = vv_buf_{tag};"

def transferName (ty : Ty) : String :=
  match ty with
  | .buf e | .slots e => stateName ty ++ "_take_" ++ bufferLabel e
  | t => "vv_take_" ++ Snapshot.label t

def ownerResultName : Ty → String
  | .buf e => "vv_buffer_result_" ++ bufferLabel e
  | .slots _ => "vv_slot_state"
  | t => Snapshot.carrier t true

/-- Share nested field checks when deciding which elements a host may access. -/
@[noinline] def bufferVisibility (records : List Record) (l : Layout) (types : List Ty) :=
  Thunk.mk fun _ => ObjectShape.plainQuery records <| types.filterMap fun
    | .buf t => if l.nestedProduct t then some t else none
    | _ => none

private def transferAliases (l : Layout) : Ty → List Ty
  | .buf e => (l.aliasTypes e).map Ty.buf
  | .slots e => (l.aliasTypes e).map Ty.slots
  | t => l.aliasTypes t

/-- Each incoming handle names its C++ owner. Among results, only a
    buffer needs a distinct handle to record its element type. -/
def transferDeclaration? (plain : Thunk {get // get = ObjectShape.plainElement records})
    (l : Layout) (ty : Ty) (result := false) : Option String := do
  guard (!result || (ty matches .buf _))
  let spell := if result then ownerResultName else transferName
  let name := spell ty
  let (base,decl,owner) : String × List String × String := match ty with
    | .buf e =>
      let visible := plain.get.val e
      let aliases := if visible then [] else ["#ifdef __cplusplus",opaqueAlias l e,"#endif"]
      ("vv_buffer",aliases,bufferOwner e visible)
    | .slots _ => ("vv_slots",[],"::vive::slot_state")
    | t => (l.ctype t, [], Snapshot.cppType t true)
  let guard_ := "VV_DEFINED_" ++ name
  let typed := ["#ifdef __cplusplus","  using owner_type = " ++ owner ++ ";","#endif"]
  let members := if result then ["  vv_buffer_state state;"] else
    ["  " ++ base ++ " *store;", "  void (*drop)(" ++ base ++ " *);"]
  let aliases := transferAliases l ty
  return String.intercalate "\n" <| ["#ifndef " ++ guard_,"#define " ++ guard_] ++ decl ++
    ["typedef struct " ++ name ++ " {"] ++ members ++ typed ++ ["} " ++ name ++ ";"] ++
    aliases.map (fun a => s!"typedef {name} {spell a};") ++ ["#endif"]

/-- A forward declaration uses C's tag namespace. Only its public
    typedefs can collide with function names. Transfers issue complete handles. -/
private def slotSymbols (l : Layout) (find : String → Option Record) (slot : Ty × MethodMode) : List String :=
  let t := slot.1
  let take := Foreign.takesOwner find slot
  if take || Foreign.givesOwner find slot then
    let state := if Foreign.isStore t then [] else Snapshot.symbols l t true
    if take || (t matches .buf _) then
      state ++ (t :: transferAliases l t).map (if take then transferName else ownerResultName)
    else state
  else if let some target := Foreign.privateCarrier? find slot then
    (Snapshot.forwardTags (slot.2 == .edit)).flatMap fun tag => (l.aliasTypes target).map tag
  else []

/-- A provider only needs the C handle inventory if its name begins with `vv_`. -/
def issuedCarriers (records : List Record) (l : Layout) (roots : List Ty) (owned : Std.HashSet Ty) : Thunk (List String) :=
  if roots.isEmpty && l.products.isEmpty then Thunk.pure [] else Thunk.mk fun _ =>
    let handles := roots.flatMap fun t => Snapshot.symbols l t (owned.contains t)
    let slots := l.types.flatMap fun t => Id.run do
      let .named n _ := t | return []
      let some r := l.products[n]? | return []
      return r.vtable.flatMap Prod.snd
    handles ++ (Analysis.unique slots).flatMap (slotSymbols l (findDecl? records Record.name))

end Vive.Core.Native.HostABI
