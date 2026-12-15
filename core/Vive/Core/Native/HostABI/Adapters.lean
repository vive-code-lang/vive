-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures

namespace Vive.Core.Native.HostABI

/-- Restoring pthread cancellation can unwind the caller's C++ stack. -/
def noexceptFor (protectCancellation : Bool) :=
  if protectCancellation then "" else " noexcept"

/-- If no parameter changes representation, import the entry itself.
    Direct calls redirected by the inline header need the local name too. -/
def borrowedName (symbol : String) (embedded : Bool) :=
  let name := if embedded then s!"VIVE_INLINE_FN({symbol})" else symbol
  cppSpans ++ "\nnamespace vive::borrowed { using ::" ++ name ++ "; }\n#endif\n"

/-- The C prototype and its optional C++ adapter share the same ordered
    parameters. A range is a pointer and a count in units of its element. -/
inductive Parameter where
  | single (ty name : String)
  | pointer (ty name : String)
  | wrapped (ty cpp name : String) (take : Bool := false)
  | reader (ty cpp name : String)
  | range (elem : String) (index : Nat) (bytes : Bool := false) (lender : Bool := false)

def Parameter.consumed (ty cpp name : String) : Parameter := .wrapped ty cpp name true

@[inline] def Parameter.physical (field : String → String → α) : Parameter → List α
  | .single ty name | .pointer ty name | .wrapped ty _ name _ => [field ty name]
  | .reader ty _ name => [field (ty ++ " ") name]
  | .range t i .. => [field (t ++ " *") s!"p{i}", field "size_t " s!"n{i}"]

def Parameter.c := Parameter.physical (fun ty name => ty ++ name)
private def Parameter.raw := Parameter.physical fun _ name => name

/-- Use the same physical arguments for C declarations and dynamic clients. -/
structure Prototype where
  symbol : String
  result : String
  parameters : List Parameter
  resultFields : List (String × String) := []
  objects : List Object.Declaration := []

def Prototype.declare (p : Prototype) (embedded : Bool) :=
  (if embedded then "static inline " else "") ++ p.result ++ " " ++ p.symbol ++
  "(" ++ cParameters (p.parameters.flatMap Parameter.c) ++ ")"

def Prototype.types (p : Prototype) : List String :=
  p.result :: p.parameters.flatMap (Parameter.physical fun ty _ => ty.trimRight)

/-- An explicitly aligned typedef needs more than the ordered C fields. -/
@[inline] def Prototype.layouts (p : Prototype) (value : String → α) (callback : List String → α) :
    List (String × List (String × α)) := Id.run do
  let mut layouts := []
  for d in p.objects do
    let some name := d.name | continue
    let some type_ := d.publicType? | continue
    let fields ← match type_.members with
      | .product (.array e n) => pure [("data",value s!"{e} [{n}]")]
      | .product (.record 1 []) => pure [("unused",value "unsigned char")]
      | .product (.record 1 fs) => pure (fs.map fun f => (f.name,value f.type_))
      | .product (.record ..) => continue
      | .table methods _ =>
        let table := tableName name
        let entries := methods.map fun m => (m.name,callback (Object.Callback.result :: m.arguments))
        layouts := (table,entries) :: layouts
        pure (receiverFields table fun label ty => (label,value ty))
    layouts := (name,fields) :: layouts
  return layouts.reverse

private def spanType (ty : String) (bytes : Bool) :=
  (if bytes then "detail::bytes" else "std::span") ++ s!"<{ty}>"

def Parameter.field : Parameter → String
  | .range _ i .. => s!"x{i}"
  | .single _ n | .pointer _ n | .wrapped _ _ n _ | .reader _ _ n => n

private def Parameter.cpp (p : Parameter) (binding := false) (loaned := false) : String := match p with
  | .single ty name | .pointer ty name => ty ++ name
  | .wrapped _ cpp name false => s!"detail::lender<{cpp}> {name}"
  -- Binding remembers the address. Each invocation supplies the owner again.
  | .wrapped _ cpp name true => cpp ++ (if binding then "& " else "&& ") ++ name
  | .reader _ cpp name => cpp ++ " " ++ name
  | .range t i bytes lender =>
    let view := spanType t bytes
    (if lender || (binding && !loaned) then s!"detail::retained<{view}>" else view) ++ s!" p{i}"

private def Parameter.args : Parameter → List String
  | .single _ name | .pointer _ name => [name]
  | .wrapped _ _ name false => [name ++ ".address()"]
  | .wrapped _ _ name true => [s!"detail::handle_access::address({name})"]
  | .reader _ _ name => [s!"detail::handle_access::read({name})"]
  | .range _ i .. => [s!"p{i}.data()", s!"p{i}.size()"]

inductive BoundPart where
  | whole | dispatch | execute
  deriving BEq

inductive Form where
  | ordinary | site | bound (part : BoundPart)
  deriving BEq

def Form.prepared (form : Form) := form matches .bound _

def borrowed (symbol ret : String) (params : List Parameter) (embedded : Bool) (form : Form)
    (extra : List String := []) (loans : Std.HashSet String := {}) :=
  let formals := params.map fun p => p.cpp form.prepared (loans.contains p.field)
  let (guardName,name,target,formals) := match form with
    | .bound _ =>
      ("VV_BOUND_SPANS_" ++ symbol, "bind", "site.bind", s!"::vive::bound_call<&::{symbol}> &site" :: formals)
    | .site =>
      ("VV_SITE_SPANS_" ++ symbol, "call", "site", s!"::vive::call_site<&::{symbol}> &site" :: formals)
    | .ordinary =>
      ((if embedded then "VV_INLINE_SPANS_" else "VV_SPANS_") ++ symbol, symbol, "::" ++ symbol, formals)
  let entry := if embedded && form == Form.ordinary then
    [s!"#ifdef VV_SPANS_{symbol}", s!"VV_HEADER_ENTRY(::vive::borrowed::, {symbol})", "#endif"]
    else []
  -- Ordinary ranges borrow only for the call. A returned loan or a bound
  -- call also needs the full lender and handle adapters.
  let plain := form == Form.ordinary && params.all (· matches .single .. | .pointer .. | .range _ _ _ false)
  let header := if plain then "#include \"vive_spans.h\"" else "#include \"vive_borrowed.h\""
  String.intercalate "\n" ([
    s!"{cppSpans} && !defined({guardName})",
    "#define " ++ guardName, "extern \"C++\" {", header,
    "namespace vive::borrowed {",
    "VV_BORROWED_INLINE " ++ ret ++ " " ++ name ++ "(" ++ cParameters formals ++ ") {",
    "  return " ++ target ++ "(" ++ String.intercalate ", " (params.flatMap Parameter.args) ++ ");",
    "}"] ++ extra ++ ["} }"] ++ entry ++ ["#endif",""])

/-- A pointer publishes its pointee. A lender publishes the typed C++ value
    represented by the raw descriptor. -/
private def Parameter.resultSlot? : Parameter → Option String
  | .pointer ty _ => some ty
  | .wrapped _ ty _ false => some (ty ++ " *")
  | _ => none

/-- Linked readers reuse the typed entry. An inline reader owns the result
    slots and supplies the same worker body with input-only range checks. -/
def projection (symbol : String) (inputs outputs : List Parameter) (body : Option String)
    (widths resultWidths : List Nat) : String := Id.run do
  let some slots := outputs.mapM Parameter.resultSlot? | return ""
  let types := String.intercalate ", " (List.zipWith (fun w ty =>
    if w == 0 then ty else nativeType w ty ++ " *") resultWidths slots)
  let floats := if widths.any (· != 0) then
      "  static constexpr unsigned char floats[] = {" ++ String.intercalate "," (widths.map toString) ++ "};\n"
    else ""
  let key := if body.isSome then s!"VIVE_INLINE_FN({symbol})" else symbol
  let unique := (if body.isSome then "VV_INLINE_GET_" else "VV_GET_") ++ symbol
  let reader := match body with
    | none => [
      "template<> struct detail::linked<&" ++ key ++ "> {",
      floats ++ "  using results = void(" ++ types ++ ");"]
    | some code =>
      let call := "[](" ++ cParameters ((inputs ++ outputs).flatMap Parameter.c) ++ ") -> bool {\n" ++ code
      ["template<> struct detail::projection<&" ++ key ++ "> {",
       floats ++ "  template<bool FP = false>",
       "  VV_BORROWED_INLINE auto get(" ++ cParameters (inputs.map fun p => p.cpp) ++ ") {",
       "    return detail::slot_values<FP, " ++ types ++
         ">::collect(" ++ String.intercalate ", " (call :: inputs.flatMap Parameter.args) ++ ");",
       "  }"]
  return String.intercalate "\n" ([
    cppSpans ++ " && !defined(" ++ unique ++ ")", "#define " ++ unique,
    "extern \"C++\" {", "#include \"vive_results.h\"", "namespace vive::borrowed {"] ++
    reader ++ ["};", "} }", "#endif", ""])

/-- Fields saved by the binder. For a fresh loan these contain integers only. -/
private structure Saved where
  ty : String
  name : String
  value : String

private def Parameter.keys (p : Parameter) (cpp := false) : List Saved :=
  let raw := if cpp then p.args else p.raw
  let address : Saved := ⟨"uintptr_t ", p.field, "(uintptr_t)" ++ raw.head!⟩
  match p with
  | .range _ i .. => [address, ⟨"size_t ", s!"n{i}", raw[1]!⟩]
  | .reader .. =>
    [{address with value := address.value ++ ".value"},
     ⟨"uintptr_t ", p.field ++ "_domain", address.value ++ ".domain"⟩]
  | _ => [address]

/-- Keep selected arguments in a frame. Execution receives the remaining
    values and fresh loans in declaration order. -/
structure BoundFrame where
  symbol : String
  abi : List Parameter
  addresses : List Parameter
  arguments : List Parameter
  loans : Std.HashSet String
  fields : List String
  save : List String
  checks : List String

def BoundFrame.ofParams (symbol : String) (abi : List Parameter) (descriptor : Nat → String)
    (loans : Std.HashSet String := {}) (bind : Parameter → Bool := fun p => !(p matches .single ..)) : BoundFrame :=
  let loaned := fun (p : Parameter) => loans.contains p.field
  let addresses := abi.filter bind
  let arguments := abi.filter fun p => !bind p || loaned p
  let stored : List Saved := addresses.flatMap fun p =>
    if loaned p then p.keys else
    match p with
    | .range _ i .. => [⟨descriptor i ++ " ",p.field,p.field⟩]
    | _ => p.physical fun ty name => ⟨ty,name,name⟩
  { symbol, abi, addresses, arguments, loans,
    fields := stored.map fun x => x.ty ++ x.name ++ ";",
    save := stored.map fun x => s!"  frame->{x.name} = {x.value};",
    checks := (addresses.filter loaned).flatMap fun p => p.keys.map fun x =>
      s!"  if (frame->{x.name} != {x.value}) return false;" }

def frameImports (names : List String) :=
  "namespace detail { " ++ String.intercalate " " (names.map fun name => "using ::" ++ name ++ ";") ++ " }"

/-- Generated units can include a package header from a host provider. -/
private def frameDecl (key tag fields worker : String) :=
  let guardName := "VV_FRAME_" ++ key
  "#ifndef " ++ guardName ++ "\n#define " ++ guardName ++ "\nstruct " ++ tag ++
    " { " ++ fields ++ " };\n" ++ worker ++ "#endif"

def frameStorage (tag fields : String) := frameDecl tag tag fields ""

namespace BoundFrame

def sameAddresses (b : BoundFrame) : Std.HashMap String String := Id.run do
  let mut same := {}
  for p in b.addresses do
    let old := "frame->" ++ p.field
    let keys := if b.loans.contains p.field then
      p.keys.map fun x => s!"frame->{x.name} == {x.value}"
    else match p with
      | .reader _ _ n => [s!"{old}.value == {n}.value", s!"{old}.domain == {n}.domain"]
      | .range _ i .. => [s!"(uintptr_t){old}.data == (uintptr_t)p{i}", s!"{old}.len == n{i}"]
      | _ => [old ++ " == " ++ p.field]
    same := same.insert p.field (String.intercalate " && " keys)
  return same

def tag (b : BoundFrame) := "vv_bound_" ++ b.symbol

def storage (b : BoundFrame) := frameStorage b.tag (String.intercalate " " ("uintptr_t owner;" :: b.fields))

private def withFrame (entry frame : String) (args : List String) :=
  args.foldl (fun s arg => s ++ ", " ++ arg) (entry ++ "(" ++ frame) ++ ")"

private def signature (entry frame : String) (params : List Parameter) :=
  withFrame ("bool " ++ entry) frame (params.flatMap Parameter.c)

private def bindEntry (b : BoundFrame) := "vv_bind_" ++ b.symbol
private def frameParam (b : BoundFrame) := "struct " ++ b.tag ++ " *frame"

def bindSignature (b : BoundFrame) := signature b.bindEntry b.frameParam b.addresses

def load (b : BoundFrame) (uses : String → Bool := fun _ => true) :=
  b.addresses.filterMap fun p =>
    if (p matches .range ..) || !uses p.field || b.loans.contains p.field then none
    else some s!"  {p.c.head!} = frame->{p.field};"

private def runEntry (b : BoundFrame) := "vv_run_" ++ b.symbol
def runSignature (b : BoundFrame) := signature b.runEntry "const void *context" b.arguments

def live (b : BoundFrame) : List String :=
  [s!"  const struct {b.tag} *frame = (const struct {b.tag} *)context;",
   "  if (frame->owner != (uintptr_t)frame) return false;"] ++ b.checks

private def execution (b : BoundFrame) := "vv_exec_" ++ b.symbol
def executeAs (b : BoundFrame) (name : String) := signature b.execution ("const struct " ++ b.tag ++ " *" ++ name) b.arguments
def executeSignature (b : BoundFrame) := b.executeAs "frame"

def declareStorage (b : BoundFrame) (declared : Bool) :=
  if declared then "" else b.storage ++ "\n"

def declaration (b : BoundFrame) (declared := false) :=
  b.declareStorage declared ++ "extern " ++ b.executeSignature ++ ";\n"

/-- An immutable frame confined to one activation. -/
def localDecl (b : BoundFrame) :=
  frameDecl b.symbol b.tag (String.intercalate " " b.fields) (hidden b.executeSignature ++ ";\n")

def stackValue (b : BoundFrame) (name : String) (actuals : List String) :=
  let init := b.addresses.zipWith (fun param arg => match param with
    | .pointer ty _ => "(" ++ ty ++ ")" ++ arg
    | _ => arg) actuals
  "  const struct " ++ b.tag ++ " " ++ name ++ " = {" ++ String.intercalate ", " init ++ "};"

/-- Use the same typed descriptors and fresh-loan keys as a persistent bind.
    The frame and all its addresses live through this one synchronous call. -/
def temporary (b : BoundFrame) : List String :=
  [s!"  struct {b.tag} current, *frame = &current;"] ++ b.save ++
    ["  frame->owner = (uintptr_t)frame;"]

def invoke (b : BoundFrame) (frame : String) (actuals : List String) :=
  "  return " ++ withFrame b.execution frame actuals ++ ";\n}"

def forward (b : BoundFrame) := b.invoke "frame" (b.arguments.flatMap Parameter.raw)

/-- Only watched or reborrowed inputs need a descriptor when reusing the frame. -/
private def calls (b : BoundFrame) : List String :=
  let param := fun (p : Parameter) => if b.loans.contains p.field then p.cpp else match p with
    | .single ty n => ty ++ n
    | .pointer ty n => s!"detail::bindable<{ty}> auto&& {n}"
    | .wrapped _ cpp n _ => s!"detail::bindable<{cpp}&> auto&& {n}"
    | .reader _ cpp n => s!"detail::readable<{cpp}> auto&& {n}"
    | .range t i bytes _ => s!"detail::bindable<{spanType t bytes}> auto&& p{i}"
  let change := b.addresses.flatMap fun p =>
    if b.loans.contains p.field then
      (p.keys true).map fun x => s!"frame.{x.name} != {x.value}"
    else [s!"detail::changed({p.raw.head!}, frame.{p.field})"]
  let bindings := "site" :: b.addresses.map fun p => s!"detail::argument({p.raw.head!})"
  let receiver := s!"::vive::bound_call<&::{b.symbol}> &site"
  let args := receiver :: b.abi.map param
  let run := "  return site(" ++ String.intercalate ", " (b.arguments.flatMap Parameter.args) ++ ");"
  let direct := if b.loans.isEmpty then [] else
    let live := ("const " ++ receiver) :: b.arguments.map fun p => p.cpp
    ["VV_BORROWED_INLINE bool call(" ++ cParameters live ++ ") {", run, "}"]
  let stale := "frame.owner != reinterpret_cast<uintptr_t>(&frame)" :: change
  direct ++ [ "VV_BORROWED_INLINE bool call_bound(" ++ cParameters args ++ ") {",
    "  const auto& frame = ::vive::detail::bound_access::frame(site);",
    "  if (" ++ String.intercalate " || " stale ++ ") {",
    "    if (!::vive::borrowed::bind(" ++ String.intercalate ", " bindings ++ ")) return false;",
    "  }", run, "}" ]

private def cCalls (b : BoundFrame) :=
  let same := b.sameAddresses
  let params := withFrame b.symbol b.frameParam (b.abi.flatMap Parameter.c)
  let bind := withFrame b.bindEntry "frame" (b.addresses.flatMap Parameter.raw)
  let run := withFrame b.runEntry "frame" (b.arguments.flatMap Parameter.raw)
  let call := fun name (watched : List Parameter) =>
    let live := "frame->owner == (uintptr_t)frame" :: watched.map fun p => same[p.field]!
    "static inline bool " ++ name ++ params ++ " {\n  if (!(" ++ String.intercalate " && " live ++
      ")) {\n    if (!" ++ bind ++ ") return false;\n  }\n  return " ++ run ++ ";\n}"
  call "vv_call_bound_" b.addresses ++ "\n" ++
    if b.loans.isEmpty then "" else call "vv_call_retained_" (b.addresses.filter fun p => b.loans.contains p.field)

def header (b : BoundFrame) (protectCancellation : Bool) :=
  let spec := noexceptFor protectCancellation
  let method := fun (name symbol : String) (params : List Parameter) (qualifier : String) =>
    "    bool " ++ name ++ "(" ++ String.intercalate ", " (params.flatMap Parameter.c) ++ ")" ++ qualifier ++ " {\n" ++
    "        return detail::" ++ withFrame symbol "&frame_" (params.flatMap Parameter.raw) ++ ";\n    }"
  let inputs := b.arguments.flatMap fun p => match p with
    | .range t .. => [t ++ " (&)[]"]
    | _ => p.physical fun ty _ => ty.trim
  let ranges := borrowed b.symbol "bool" b.addresses false (.bound .whole) b.calls b.loans
  String.intercalate "\n" [
    s!"#ifndef VV_BOUND_CALL_{b.symbol}",
    s!"#define VV_BOUND_CALL_{b.symbol}", hostInclude,
    b.storage, cLinkage (b.bindSignature ++ ";"),
    "#ifdef __cplusplus", "extern \"C\" " ++ b.runSignature ++ spec ++ ";",
    "#else", b.runSignature ++ ";", "#endif",
    b.cCalls,
    "#ifdef __cplusplus", "extern \"C++\" { namespace vive {",
    "template<auto Entry> class bound_call;",
    "namespace detail { struct bound_access; }", frameImports [b.tag, b.bindEntry, b.runEntry],
    "template<> class bound_call<&" ++ b.symbol ++ "> {",
    "    friend struct detail::bound_access;",
    "    static constexpr auto run = &detail::" ++ b.runEntry ++ ";",
    "    detail::" ++ b.tag ++ " frame_{};",
    "public:", "    using vv_inputs = void(" ++ cParameters inputs ++ ");",
    "    void reset() noexcept { frame_.owner = 0; }",
    method "bind" b.bindEntry b.addresses " noexcept",
    method "operator()" b.runEntry b.arguments (" const" ++ spec),
    "};", "} }", "#endif", "#endif", ranges]

end BoundFrame
end Vive.Core.Native.HostABI
