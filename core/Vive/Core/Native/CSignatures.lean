import Vive.Identifier
import Vive.Core.Foreign.Parameters
import Vive.Core.CLayout.Types

/-! C parameter lists and declarations shared by native workers and host wrappers. -/
namespace Vive.Core.Native

/-- Use (void) for a C11 prototype with no parameters. -/
def HostABI.cParameters (parameters : List String) : String :=
  if parameters.isEmpty then "void" else String.intercalate ", " parameters

private def recordTag (symbol : String) (position : Nat) : String :=
  s!"vv_foreign_{symbol}_out{position}"

def foreignField (name : String) (index : Nat) : String :=
  if Identifier.valid name then "out_" ++ name else "out" ++ toString index

def foreignObjectType (param : Foreign.Param) (symbol : String := "") (position : Nat := 0) : String :=
  match param with
  | .wordIn | .wordOut => "uint64_t"
  | .objectIn t | .objectOut t | .objectRef t | .objectSlice t => objectName t
  | .bufferIn | .bufferOut => "vv_buffer"
  | .readBytes => "vv_bytes"
  | .writeBytes => "vv_mutbytes"
  | .recordOut _ => "struct " ++ recordTag symbol position
  | .callback _ => "void *"

/-- The same C types are used in provider prototypes and callback definitions. -/
def foreignArguments (p : Foreign.Param) (symbol := "") (i := 0) : List String :=
  let ty := foreignObjectType p symbol i
  match p with
  | .wordIn | .objectIn _ | .bufferIn => [ty]
  | .objectRef _ => ["const " ++ ty ++ " *"]
  | .objectSlice _ => ["const " ++ ty ++ " *", "size_t"]
  | .wordOut | .objectOut _ | .bufferOut | .recordOut _ => [ty ++ " *"]
  | .readBytes => ["const uint8_t *", "size_t"]
  | .writeBytes => ["uint8_t *", "size_t"]
  | .callback _ => [ty]

private def foreignParams (symbol : String) (params : List Foreign.Param) : String :=
  HostABI.cParameters (params.zipIdx.flatMap fun (p,i) =>
    if let .callback slots := p then
      let args := (Foreign.callbackParams slots).flatMap fun s => foreignArguments s
      ["bool (*)(" ++ HostABI.cParameters ("void *" :: args) ++ ")", "void *"]
    else foreignArguments p symbol i)

private def recordDefinitions (symbol : String) (params : List Foreign.Param) : String :=
  String.join <| params.zipIdx.filterMap fun (p,i) => do
    let .recordOut fields := p | none
    let tag := recordTag symbol i
    let names := fields.zipIdx.map fun (name,n) => foreignField name n
    -- Equal declarations share their definition. Different layouts for the same
    -- tag must also be diagnosed when separately issued headers meet in C.
    let guardName := names.foldl (fun g n => s!"{g}_{n.length}_{n}") ("VV_DEFINED_" ++ tag)
    let members := names.map fun n => "  uint64_t " ++ n ++ ";"
    return String.intercalate "\n" (["#ifndef " ++ guardName, "#define " ++ guardName, "struct " ++ tag ++ " {"] ++
      members ++ ["};", "#endif", ""])

private def prototype (symbol : String) (params : List Foreign.Param) :=
  s!"extern bool {symbol}({foreignParams symbol params});"

def foreignDeclaration (symbol : String) (params : List Foreign.Param) : String :=
  recordDefinitions symbol params ++ prototype symbol params

/-- Shared providers appear in multiple root headers. As with record tags,
    guard equivalent declarations and let C diagnose incompatible shapes. -/
def foreignPrototype (symbol : String) (params : List Foreign.Param) : String :=
  let shape := String.join (params.map fun
    | .wordIn => "w" | .wordOut => "W" | .bufferIn => "b" | .bufferOut => "B"
    | .readBytes => "s" | .writeBytes => "S" | .recordOut _ => "R"
    | .objectIn t => "i" ++ Identifier.component t.spelling
    | .objectOut t => "o" ++ Identifier.component t.spelling
    | .objectRef t => "r" ++ Identifier.component t.spelling
    | .objectSlice t => "v" ++ Identifier.component t.spelling
    | .callback slots => "c" ++ Identifier.component (String.join <| slots.map fun (t,live) =>
        (if live then "i" else "o") ++ Identifier.component t.spelling))
  let key := s!"VV_PROVIDER_{symbol}_{shape}"
  recordDefinitions symbol params ++ s!"#ifndef {key}\n#define {key}\n{prototype symbol params}\n#endif"

def foreignTypeCheck (symbol : String) (params : List Foreign.Param) : String :=
  recordDefinitions symbol params ++
    s!"_Static_assert(_Generic(&{symbol}, bool (*)({foreignParams symbol params}): 1, default: 0), \"incompatible Vive provider {symbol}\");"

def HostABI.resultIncludes := "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"

def providerHeaderStart (symbol : String) : String :=
  s!"/* Vive foreign providers for {symbol} */\n"

/-- The wrapper's header already supplies its standard C types. A buffer
    parameter additionally needs the Core runtime descriptor. -/
def providerDeclarations (providers : List (String × List Foreign.Param)) : String :=
  let buffers := providers.any fun (_,params) => params.any fun p => p == .bufferIn || p == .bufferOut
  let includes := if buffers then "#include \"vive_core.h\"\n" else ""
  includes ++ String.join (providers.map fun (name,params) => foreignPrototype name params ++ "\n")

def providerHeader? (symbol : String) (providers : List (String × List Foreign.Param))
    (objects : List String := []) : Option String := do
  let records := providers.filter fun (_,params) => params.any fun p => (p matches .recordOut _ | .callback _) || p.objectType?.isSome
  guard (!records.isEmpty)
  return providerHeaderStart symbol ++ HostABI.resultIncludes ++ String.join (objects.map (· ++ "\n")) ++ providerDeclarations records

/-- Local worker names leave the external provider visible. -/
def foreignLocalPrefix (symbol : String) : String :=
  if symbol.startsWith "a" then "b" else "a"

end Vive.Core.Native
