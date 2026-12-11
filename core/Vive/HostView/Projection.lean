-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record

/-! A host supplies field access and element strides for its own borrowed types.
    Every handle carries its call's table, so nested and concurrent calls are independent. -/
namespace Vive.HostView.Projection
open Core

/-- Both sides of a callback table use zero-based declaration order. -/
def fieldKey (record member : Nat) := s!"field_{record}_{member}"
def strideKey (record : Nat) := s!"stride_{record}"

def field (schema : List Record) (record member : String) : String := Id.run do
  let i := schema.findIdx (·.name == record)
  let j := schema[i]!.fields.findIdx (·.name == member)
  return fieldKey i j

def stride (schema : List Record) (name : String) := strideKey (schema.findIdx (·.name == name))

def ctype : Kind → String
  | .record _ => "vv_host_ref"
  | .slice _ => "vv_host_slice"
  | .text => "vv_host_text"

def rawType : Ty → String
  | .host (.record _) => "const void *"
  | .host .text => "vv_bytes"
  | .host (.slice _) => "vv_slice"
  | .boolean => "bool"
  | _ => "uint64_t"

def declarations (schema : List Record) : List String :=
  ["#include \"host_text.h\"", "struct vv_host_api;",
   "typedef struct { const void *data; const struct vv_host_api *api; } vv_host_ref;",
   "typedef struct { const void *data; size_t len; const struct vv_host_api *api; } vv_host_slice;",
   "typedef vv_bytes vv_host_text;",
   "struct vv_host_api {", "  vv_bytes (*text_at)(const void *, size_t);"] ++
  schema.zipIdx.flatMap (fun (r,i) => s!"  size_t {strideKey i};" :: r.fields.zipIdx.map fun (f,j) =>
    s!"  {rawType f.ty} (*{fieldKey i j})(const void *);") ++
  ["};",
   "static inline bool vv_host_text_equal(vv_host_text a, vv_host_text b) {",
   "  return a.len == b.len && vv_host_equal_bytes(a.data, b.data, a.len);", "}",
   "static inline vv_host_slice vv_host_slice_of(vv_slice raw, const struct vv_host_api *api) {",
   "  return (vv_host_slice){raw.data, raw.len, api};", "}"]

def readField (schema : List Record) (src record member : String) (ty : Ty) : String :=
  let api := src ++ ".api"
  let call := api ++ "->" ++ field schema record member ++ "(" ++ src ++ ".data)"
  match ty with
  | .host (.record _) => "(vv_host_ref){" ++ call ++ ", " ++ api ++ "}"
  | .host (.slice _) => "vv_host_slice_of(" ++ call ++ ", " ++ api ++ ")"
  | _ => call

def element (schema : List Record) (src index : String) : Element → String
  | .text => s!"{src}.api->text_at({src}.data, {index})"
  | .record name =>
    let width := src ++ ".api->" ++ stride schema name
    "(vv_host_ref){" ++ width ++ " ? (const unsigned char *)" ++ src ++ ".data + " ++
      index ++ " * " ++ width ++ " : " ++ src ++ ".data, " ++ src ++ ".api}"
end Vive.HostView.Projection
