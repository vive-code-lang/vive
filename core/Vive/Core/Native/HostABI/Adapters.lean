-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures

namespace Vive.Core.Native.HostABI

private def cppSpans := "#if defined(VIVE_CPP_SPANS) && defined(__cplusplus) && __cplusplus >= 202002L"

def wrappedDeclarations (aliases : List String) : String :=
  cppSpans ++ "\n" ++
   "extern \"C++\" {\n#include \"vive_borrowed.h\"\n" ++ String.intercalate "\n" aliases ++ "\n}\n#endif"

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
  | wrapped (ty cpp name : String)
  | range (elem : String) (index : Nat) (bytes : Bool := false)

def Parameter.c : Parameter → List String
  | .single ty name | .pointer ty name | .wrapped ty _ name => [ty ++ name]
  | .range t i _ => [s!"{t} *p{i}", s!"size_t n{i}"]

private def spanType (ty : String) (bytes : Bool) :=
  (if bytes then "detail::bytes" else "std::span") ++ s!"<{ty}>"

private def Parameter.cpp : Parameter → String
  | .single ty name | .pointer ty name => ty ++ name
  | .wrapped _ cpp name => s!"detail::lender<{cpp}> {name}"
  | .range t i bytes => spanType t bytes ++ s!" p{i}"

private def Parameter.args : Parameter → List String
  | .single _ name | .pointer _ name => [name]
  | .wrapped _ _ name => [name ++ ".address()"]
  | .range _ i _ => [s!"p{i}.data()", s!"p{i}.size()"]

inductive BoundPart where
  | whole | dispatch | execute
  deriving BEq

inductive Form where
  | ordinary | site | bound (part : BoundPart)
  deriving BEq

def Form.prepared (form : Form) := form matches .bound _

def borrowed (symbol ret : String) (params : List Parameter) (embedded : Bool) (form : Form)
    (extra : List String := []) :=
  let formals := params.map Parameter.cpp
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
  String.intercalate "\n" ([
    s!"{cppSpans} && !defined({guardName})",
    "#define " ++ guardName, "extern \"C++\" {", "#include \"vive_borrowed.h\"",
    "namespace vive::borrowed {",
    "VV_BORROWED_INLINE " ++ ret ++ " " ++ name ++ "(" ++ cParameters formals ++ ") {",
    "  return " ++ target ++ "(" ++ String.intercalate ", " (params.flatMap Parameter.args) ++ ");",
    "}"] ++ extra ++ ["} }"] ++ entry ++ ["#endif",""])

private def Parameter.raw : Parameter → List String
  | .single _ n | .pointer _ n | .wrapped _ _ n => [n]
  | .range _ i _ => [s!"p{i}", s!"n{i}"]

/-- Stable loans and output addresses are separated from by-value operands.
    A range lives in the frame as the same descriptor the worker accepts. -/
structure BoundFrame where
  symbol : String
  abi : List Parameter
  fixed : List Parameter
  values : List Parameter
  fields : List String
  save : List String

def BoundFrame.ofParams (symbol : String) (abi : List Parameter) (descriptor : Nat → String) : BoundFrame :=
  let (values,fixed) := abi.partition (· matches .single ..)
  let fields := fixed.map fun
    | .range _ i _ => (s!"{descriptor i} x{i}", s!"x{i}")
    | .pointer ty n | .wrapped ty _ n | .single ty n => (ty ++ n, n)
  { symbol, abi, fixed, values,
    fields := fields.map fun (decl,_) => decl ++ ";",
    save := fields.map fun (_,n) => s!"  frame->{n} = {n};" }

namespace BoundFrame

def tag (b : BoundFrame) := "vv_bound_" ++ b.symbol

def storage (b : BoundFrame) :=
  "struct " ++ b.tag ++ " { uintptr_t owner; " ++ String.intercalate " " b.fields ++ " };"

def bindSignature (b : BoundFrame) :=
  "bool vv_bind_" ++ b.symbol ++ "(" ++
    cParameters (("struct " ++ b.tag ++ " *frame") :: b.fixed.flatMap Parameter.c) ++ ")"

def load (b : BoundFrame) (uses : String → Bool := fun _ => true) :=
  b.fixed.filterMap fun
    | .pointer ty n | .wrapped ty _ n => if uses n then some s!"  {ty}{n} = frame->{n};" else none
    | _ => none

private def signature (b : BoundFrame) (entry : String) :=
  "bool " ++ entry ++ "(" ++
    cParameters (("const struct " ++ b.tag ++ " *frame") :: b.values.flatMap Parameter.c) ++ ")"

def runSignature (b : BoundFrame) := b.signature ("vv_run_" ++ b.symbol)
private def execution (b : BoundFrame) := "vv_exec_" ++ b.symbol
def executeSignature (b : BoundFrame) := b.signature b.execution

def forward (b : BoundFrame) :=
  "  return " ++ b.execution ++ "(" ++
    String.intercalate ", " ("frame" :: b.values.flatMap Parameter.raw) ++ ");\n}"

/-- Keep the caller's range types until the frame needs binding. Only watched
    inputs need a descriptor on the path that reuses the frame. -/
private def watched (b : BoundFrame) : List String :=
  let param : Parameter → String
    | .single ty n => ty ++ n
    | .pointer ty n => s!"detail::bindable<{ty}> auto&& {n}"
    | .wrapped _ cpp n => s!"detail::bindable<{cpp}&> auto&& {n}"
    | .range t i bytes => s!"detail::bindable<{spanType t bytes}> auto&& p{i}"
  let fixed := b.fixed.map fun
    | .range _ i _ => (s!"p{i}", s!"x{i}")
    | .pointer _ n | .wrapped _ _ n | .single _ n => (n, n)
  let change := fixed.map fun (name, field) => s!"detail::changed({name}, frame.{field})"
  let bindings := "site" :: fixed.map fun (name, _) => s!"detail::argument({name})"
  let args := s!"::vive::bound_call<&::{b.symbol}> &site" :: b.abi.map param
  let stale := "frame.owner != reinterpret_cast<uintptr_t>(&frame)" :: change
  [ "VV_BORROWED_INLINE bool call_bound(" ++ cParameters args ++ ") {",
    "  const auto& frame = ::vive::detail::bound_access::frame(site);",
    "  if (" ++ String.intercalate " || " stale ++ ") {",
    "    if (!::vive::borrowed::bind(" ++ String.intercalate ", " bindings ++ ")) return false;",
    "  }",
    "  return site(" ++ String.intercalate ", " (b.values.flatMap Parameter.raw) ++ ");",
    "}" ]

def header (b : BoundFrame) :=
  let method := fun (name symbol : String) (params : List Parameter) (qualifier : String) =>
    "    bool " ++ name ++ "(" ++ String.intercalate ", " (params.flatMap Parameter.c) ++ ")" ++ qualifier ++ " noexcept {\n" ++
    "        return detail::" ++ symbol ++ "(" ++ String.intercalate ", " ("&frame_" :: params.flatMap Parameter.raw) ++ ");\n    }"
  let ranges := borrowed b.symbol "bool" b.fixed false (.bound .whole) b.watched
  String.intercalate "\n" [
    s!"#if defined(__cplusplus) && !defined(VV_BOUND_CALL_{b.symbol})",
    s!"#define VV_BOUND_CALL_{b.symbol}", "#include \"vive_core.h\"",
    "extern \"C++\" { namespace vive {",
    "template<auto Entry> class bound_call;",
    "namespace detail { struct bound_access;", b.storage, "extern \"C\" " ++ b.bindSignature ++ ";",
    "extern \"C\" " ++ b.runSignature ++ ";", "}",
    "template<> class bound_call<&" ++ b.symbol ++ "> {",
    "    friend struct detail::bound_access;",
    "    detail::" ++ b.tag ++ " frame_{};",
    "public:", "    void reset() noexcept { frame_.owner = 0; }",
    method "bind" ("vv_bind_" ++ b.symbol) b.fixed "",
    method "operator()" ("vv_run_" ++ b.symbol) b.values " const",
    "};", "} }", "#endif", ranges]

end BoundFrame
end Vive.Core.Native.HostABI
