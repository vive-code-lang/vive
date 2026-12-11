-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Projection
import Vive.HostView.Rust

/-! Emit the C and Rust sides of a host field adapter. -/
namespace Vive.HostView.Rust.Adapter
open Core

private def memberGetter (name : String) (ty : Ty) (m : Member) (shape : Option String) : List String := Id.run do
  let offset := name ++ "_offset"
  let word := if let some (w, _) := m.variant then "uint" ++ (w.drop 1) ++ "_t" else Projection.rawType ty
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
    ["static inline " ++ Projection.rawType ty ++ " " ++ fname ++ "(const void *record) {",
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
    The host supplies the strides and verifies any layout specialization. -/
def symbolPrefix (symbol : String) := s!"vv_rust_{symbol.length}_{symbol}"

def direct (schema : List Record) (symbol : String) (members : List Member) (rootViews : List (String × String)) (shapes : List MemberShape) : List String × List String := Id.run do
  let symbol := symbolPrefix symbol
  let hidden := "extern __attribute__((visibility(\"hidden\"))) "
  let mut declarations := [hidden ++ s!"vv_bytes {symbol}_text_at(const void *, size_t);"]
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
  let mut fields := [".text_at = " ++ selectedTextAt]
  for r in schema do
    let width := Projection.stride schema r.name
    let shape := shapes.find? (·.record == r.name)
    declarations := declarations ++ [hidden ++ s!"const size_t {symbol}_{width};"]
    if let some sh := shape then
      declarations := declarations ++ ["#ifdef VV_RUST_MEMBER_SHAPES", "#define " ++ symbol ++ "_" ++ width ++ "_shaped sizeof(struct vv_host_" ++ sh.tag ++ ")", "#else", "#define " ++ symbol ++ "_" ++ width ++ "_shaped " ++ symbol ++ "_" ++ width, "#endif"]
    let selected := s!"{symbol}_{width}"
    fields := fields ++ [s!".{width} = " ++ (if shape.isSome then s!"(shaped ? {selected}_shaped : {selected})" else selected)]
    for f in r.fields do
      let key := Projection.field schema r.name f.name
      declarations := declarations ++ [hidden ++ s!"{Projection.rawType f.ty} {symbol}_{key}(const void *);"]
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

def table (schema : List Record) (concrete : Option String) (symbol : String) (members : List Member) : String := Id.run do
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
    let symbol := symbolPrefix symbol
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

end Vive.HostView.Rust.Adapter
