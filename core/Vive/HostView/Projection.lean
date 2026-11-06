-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.C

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

/-- A known host implementation gives the linker direct edges to Rust accessors.
    Strides and the string policy still come from the host's actual Rust types. -/
def adapterPrefix (symbol : String) := s!"vv_rust_{symbol.length}_{symbol}"

def direct (schema : List Record) (symbol : String) : List String × List String := Id.run do
  let symbol := adapterPrefix symbol
  let hidden := "extern __attribute__((visibility(\"hidden\"))) "
  let mut declarations := [hidden ++ s!"const bool {symbol}_short_text;", hidden ++ s!"vv_bytes {symbol}_text_at(const void *, size_t);"]
  let mut fields := [s!".short_text = {symbol}_short_text", s!".text_at = {symbol}_text_at"]
  for r in schema do
    let width := stride schema r.name
    declarations := declarations ++ [hidden ++ s!"const size_t {symbol}_{width};"]
    fields := fields ++ [s!".{width} = {symbol}_{width}"]
    for f in r.fields do
      let key := field schema r.name f.name
      declarations := declarations ++ [hidden ++ s!"{rawType f.ty} {symbol}_{key}(const void *);"]
      fields := fields ++ [s!".{key} = {symbol}_{key}"]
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
