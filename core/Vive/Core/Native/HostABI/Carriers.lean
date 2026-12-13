-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
    s!"  {nativeType width field.type_} {field.alias};") widths
  let values := fields.map fun f => s!"      VV_RECORD_FIELD({f.alias}),"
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

def label (t : Ty) := Naming.exposed (Naming.typeLabel t)
def carrier (t : Ty) (owned : Bool) :=
  (if owned then "vv_owned_" else "vv_snapshot_") ++ label t

def reader (t : Ty) := "vv_read_" ++ label t
def cppReader (t : Ty) := s!"::vive::value_ref<{carrier t true}, {reader t}>"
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

def cppType (t : Ty) (owned : Bool) :=
  let kind := if owned then "value_owner" else "snapshot"
  s!"::vive::{kind}<{carrier t owned}>"

def aliasDecl (t : Ty) (owned : Bool) :=
  s!"using vv_val_{label t} = {cppType t owned};" ++
  if owned then s!"\nusing vv_ref_{label t} = {cppReader t};" else ""

def loan (t : Ty) := "vv_loan_" ++ label t

/-- A method can mention a reader or loan without any exported
    constructor for its referent. Keep the canonical struct tag. -/
def forward (l : Layout) (t : Ty) (edit : Bool) : String :=
  let tags := if edit then [loan] else [(carrier · true), reader]
  String.intercalate "\n" <| tags.flatMap fun tag =>
    let actual := tag t
    s!"struct {actual};" :: (l.aliasTypes t).map fun name => s!"typedef struct {actual} {tag name};"

def state (l : Layout) (t : Ty) (owned : Bool) : String :=
  let name := carrier t owned
  let live := if owned then s!"void (*drop)({l.ctype t} *);" else "uint8_t ready;"
  let tag := if owned then name ++ " " else ""
  let key := "VV_DECL_" ++ name
  let helper := if owned then [
    s!"VV_OWNER_LOAN({loan t}, {name}, {l.ctype t})",
    s!"VV_READ_OWNER({reader t}, vv_borrow_{label t}, {name}, {l.ctype t})"] else []
  String.intercalate "\n" <| [
    "#ifndef " ++ key, "#define " ++ key,
    "typedef struct " ++ tag ++ "{ " ++ l.ctype t ++ " value; " ++ live ++ " } " ++ name ++ ";"] ++
    helper ++ ["#endif",""]

private def publicAliases (t name : Ty) (owned : Bool) : Array Object.Declaration := Id.run do
  let handle := Object.Declaration.typedef (carrier name owned) (carrier t owned)
  unless owned do return #[handle]
  let helpers := [s!"typedef {loan t} {loan name};", s!"#define vv_borrow_{label name} vv_borrow_{label t}"] ++
    ["bind", "open", "close"].map (fun op => s!"#define {loan name}_{op} {loan t}_{op}")
  return #[handle, .typedef (reader name) (reader t) helpers]

/-- Method tables and ordinary roots use exactly the same carriers. -/
def carriers (l : Layout) (roots : List Ty) (owned : Ty → Bool) : List Object.Declaration := Id.run do
  let mut out : Array Object.Declaration := #[]
  let mut types := #[]
  for t in roots do
    let mobile := owned t
    out := out.push {text := state l t mobile, publicName := some (carrier t mobile)}
    types := types.push (aliasDecl t mobile)
    for name in l.aliasTypes t do
      out := out ++ publicAliases t name mobile
      types := types.push (aliasDecl name mobile)
  return out.toList ++ [{text := wrappedDeclarations types.toList}]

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

/-- A transfer names the exact C++ owner. For a fresh result, the package
    provides a vacant state. A buffer result also records the element type. -/
def transferDeclaration (records : List Record) (l : Layout) (ty : Ty) (result := false) : String :=
  let spell := if result then ownerResultName else transferName
  let name := spell ty
  let (base,decl,owner) : String × List String × String := match ty with
    | .buf e =>
      let visible := ObjectShape.plainElement records e
      let aliases := if visible then [] else ["#ifdef __cplusplus",opaqueAlias l e,"#endif"]
      ("vv_buffer",aliases,bufferOwner e visible)
    | .slots _ => ("vv_slots",[],"::vive::slot_state")
    | t => (l.ctype t, (Snapshot.carriers l [t] fun _ => true).map (·.text), Snapshot.cppType t true)
  let guard_ := "VV_DEFINED_" ++ name
  let typed := ["#ifdef __cplusplus","  using owner_type = " ++ owner ++ ";","#endif"]
  let fields := if result && !(ty matches .buf _) then [] else
    let members := if result then ["  vv_buffer_state state;"] else
      ["  " ++ base ++ " *store;", "  void (*drop)(" ++ base ++ " *);"]
    let aliases := match ty with
      | .buf e => (l.aliasTypes e).map Ty.buf
      | .slots e => (l.aliasTypes e).map Ty.slots
      | t => l.aliasTypes t
    ["typedef struct " ++ name ++ " {"] ++ members ++ typed ++ ["} " ++ name ++ ";"] ++
      aliases.map (fun a => s!"typedef {name} {spell a};")
  String.intercalate "\n" <| ["#ifndef " ++ guard_,"#define " ++ guard_, hostInclude] ++
    [wrappedDeclarations []] ++ decl ++ fields ++ ["#endif"]

end Vive.Core.Native.HostABI
