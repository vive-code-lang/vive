-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.C
import Vive.HostView.Member

/-! A host supplies field access and element strides for its own borrowed types.
    Every handle carries its call's table, so nested and concurrent calls are independent. -/
namespace Vive.HostView.Projection
open Core

def field (schema : List Record) (record member : String) : String := Id.run do
  let i := schema.findIdx (·.name == record)
  let j := schema[i]!.fields.findIdx (·.name == member)
  return s!"field_{i}_{j}"

def stride (schema : List Record) (name : String) := "stride_" ++ toString (schema.findIdx (·.name == name))

def ctype : Kind → String
  | .record _ => "vv_host_ref"
  | .slice _ => "vv_host_slice"
  | .text => "vv_host_text"

private def rawType : Ty → String
  | .host (.record _) => "const void *"
  | .host .text => "vv_bytes"
  | .host (.slice _) => "vv_slice"
  | .boolean => "bool"
  | _ => "uint64_t"

def declarations (schema : List Record) : List String :=
  ["struct vv_host_api;",
   "typedef struct { const void *data; const struct vv_host_api *api; } vv_host_ref;",
   "typedef struct { const void *data; size_t len; const struct vv_host_api *api; } vv_host_slice;",
   "typedef struct { const uint8_t *data; size_t len; bool short_text; } vv_host_text;",
   "struct vv_host_api {", "  bool short_text;", "  vv_bytes (*text_at)(const void *, size_t);"] ++
  schema.flatMap (fun r => [s!"  size_t {stride schema r.name};"] ++ r.fields.map fun f =>
    s!"  {rawType f.ty} (*{field schema r.name f.name})(const void *);") ++
  ["};",
   "static inline vv_host_text vv_host_text_of(vv_bytes raw, const struct vv_host_api *api) {",
   "  return (vv_host_text){raw.data, raw.len, api && api->short_text};", "}",
   "static inline bool vv_host_text_equal(vv_host_text a, vv_host_text b) {",
   "  if (a.len != b.len) return false;",
   "  if (a.short_text && a.len >= 4 && a.len <= 16) {",
   "    if (a.len < 8) return !memcmp(a.data, b.data, 4) & !memcmp(a.data+a.len-4, b.data+b.len-4, 4);",
   "    return !memcmp(a.data, b.data, 8) & !memcmp(a.data+a.len-8, b.data+b.len-8, 8);",
   "  }", "  return !a.len || !memcmp(a.data, b.data, a.len);", "}",
   "static inline vv_host_slice vv_host_slice_of(vv_slice raw, const struct vv_host_api *api) {",
   "  return (vv_host_slice){raw.data, raw.len, api};", "}"]

private def memberGetter (name : String) (ty : Ty) (m : Member) (shape : Option String) : List String := Id.run do
  let offset := name ++ "_offset"
  let word := if let some (w, _) := m.variant then "uint" ++ (w.drop 1) ++ "_t" else rawType ty
  let guard := match ty with
    | .host .text => some "VIVE_RUST_STRING_DATA"
    | .host (.slice .text) => some "VIVE_RUST_STRINGS_DATA"
    | _ => none
  let read := match ty with
    | .host .text => "return vv_rust_string(p);"
    | .host (.slice .text) => "return vv_rust_strings(p);"
    | .host (.record _) => "return p;"
    | _ =>
      word ++ " value; memcpy(&value, p, sizeof value); return value" ++
        (if m.variant.isSome then " == " ++ name ++ "_tag" else "") ++ ";"
  let hidden := "extern __attribute__((visibility(\"hidden\"))) const "
  let getter := fun fname atOffset =>
    ["static inline " ++ rawType ty ++ " " ++ fname ++ "(const void *record) {",
     "  const unsigned char *p = (const unsigned char *)record + " ++ atOffset ++ ";",
     "  " ++ read, "}"]
  let implementation := [hidden ++ "size_t " ++ offset ++ ";"] ++
    (if m.variant.isSome then [hidden ++ word ++ " " ++ name ++ "_tag;"] else []) ++
    getter (name ++ "_member") offset ++ (shape.toList.flatMap fun atOffset =>
      ["#ifdef VV_RUST_MEMBER_SHAPES"] ++ getter (name ++ "_shaped") atOffset ++ ["#else", "#define " ++ name ++ "_shaped " ++ name ++ "_member", "#endif"])
  if let some g := guard then
    return ["#ifdef " ++ g] ++ implementation ++ ["#else", "#define " ++ name ++ "_member " ++ name] ++ (shape.toList.map fun _ => "#define " ++ name ++ "_shaped " ++ name) ++ ["#endif"]
  return implementation

/-- A known host implementation gives the linker direct edges to Rust accessors.
    Strides and the string policy still come from the host's actual Rust types. -/
def adapterPrefix (symbol : String) := s!"vv_rust_{symbol.length}_{symbol}"

def direct (schema : List Record) (symbol : String) (members : List Member) (rootViews : List (String × String)) (shapes : List MemberShape) : List String × List String := Id.run do
  let symbol := adapterPrefix symbol
  let hidden := "extern __attribute__((visibility(\"hidden\"))) "
  let mut declarations := [hidden ++ s!"const bool {symbol}_short_text;", hidden ++ s!"vv_bytes {symbol}_text_at(const void *, size_t);"]
  let textAt := symbol ++ "_text_at"
  let mut selectedTextAt := textAt
  if !members.isEmpty then
    declarations := declarations ++ ["#include \"rust_views.h\"", "#ifdef VIVE_RUST_STRING_DATA",
      hidden ++ "const size_t " ++ symbol ++ "_text_stride;",
      "static inline vv_bytes " ++ textAt ++ "_member(const void *base, size_t i) {",
      "  return vv_rust_string((const unsigned char *)base + i * " ++ symbol ++ "_text_stride);", "}",
      "#else", "#define " ++ textAt ++ "_member " ++ textAt, "#endif"]
    selectedTextAt := textAt ++ "_member"
  if !shapes.isEmpty then
    let columns := shapes.flatMap (·.columns)
    let needs := [("vv_rust_string_storage", "VIVE_RUST_STRING_SIZE"), ("vv_rust_strings_storage", "VIVE_RUST_STRINGS_SIZE")].filterMap fun (ty, flag) =>
      if columns.any (·.cType == ty) then some ("defined(" ++ flag ++ ")") else none
    declarations := declarations ++ ["#if " ++ (if needs.isEmpty then "1" else String.intercalate " && " needs), "#define VV_RUST_MEMBER_SHAPES 1"] ++
      (shapes.flatMap fun shape => ["struct vv_host_" ++ shape.tag ++ " {"] ++ (shape.columns.map fun col => "  " ++ col.cType ++ " " ++ col.key ++ ";") ++ ["};"]) ++ ["#endif"]
  let mut fields := [".short_text = " ++ (if shapes.isEmpty then symbol ++ "_short_text" else "short_text"), ".text_at = " ++ selectedTextAt]
  for r in schema do
    let width := stride schema r.name
    let shape := shapes.find? (·.record == r.name)
    declarations := declarations ++ [hidden ++ s!"const size_t {symbol}_{width};"]
    if let some sh := shape then
      declarations := declarations ++ ["#ifdef VV_RUST_MEMBER_SHAPES", "#define " ++ symbol ++ "_" ++ width ++ "_shaped sizeof(struct vv_host_" ++ sh.tag ++ ")", "#else", "#define " ++ symbol ++ "_" ++ width ++ "_shaped " ++ symbol ++ "_" ++ width, "#endif"]
    let selected := s!"{symbol}_{width}"
    fields := fields ++ [s!".{width} = " ++ (if shape.isSome then s!"(shaped ? {selected}_shaped : {selected})" else selected)]
    for f in r.fields do
      let key := field schema r.name f.name
      declarations := declarations ++ [hidden ++ s!"{rawType f.ty} {symbol}_{key}(const void *);"]
      let name := symbol ++ "_" ++ key
      let member := Member.find? members r.name f.name
      let root := (rootViews.lookup r.name).isSome
      let inlineMember := member.isSome && !(f.ty matches .host (.slice (.record _)))
      if root then
        declarations := declarations ++ ["static inline vv_slice " ++ name ++ "_member(const void *p) { return *(const vv_slice *)p; }"]
      else if let some m := member then
        if inlineMember then declarations := declarations ++ memberGetter name f.ty m (shape.map fun sh => "offsetof(struct vv_host_" ++ sh.tag ++ ", " ++ key ++ ")")
      let selected := name ++ (if root || inlineMember then "_member" else "")
      fields := fields ++ [s!".{key} = " ++ (if shape.isSome then s!"(shaped ? {name}_shaped : {selected})" else selected)]
  return (declarations, ["  const struct vv_host_api bound = {" ++ String.intercalate ", " fields ++ "};",
                         "  const struct vv_host_api *api = &bound;"])

def readField (schema : List Record) (src record member : String) (ty : Ty) : String :=
  let api := src ++ ".api"
  let call := api ++ "->" ++ field schema record member ++ "(" ++ src ++ ".data)"
  match ty with
  | .host (.record _) => "(vv_host_ref){" ++ call ++ ", " ++ api ++ "}"
  | .host .text => "vv_host_text_of(" ++ call ++ ", " ++ api ++ ")"
  | .host (.slice _) => "vv_host_slice_of(" ++ call ++ ", " ++ api ++ ")"
  | _ => call

def element (schema : List Record) (src index : String) : Element → String
  | .text => s!"vv_host_text_of({src}.api->text_at({src}.data, {index}), {src}.api)"
  | .record name =>
    let width := src ++ ".api->" ++ stride schema name
    "(vv_host_ref){" ++ width ++ " ? (const unsigned char *)" ++ src ++ ".data + " ++
      index ++ " * " ++ width ++ " : " ++ src ++ ".data, " ++ src ++ ".api}"
end Vive.HostView.Projection
