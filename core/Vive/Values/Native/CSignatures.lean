import Vive.Values.Foreign.Parameters

/-! C parameter lists and declarations shared by native workers and host wrappers. -/
namespace Vive.Values.Native

/-- Use (void) for a C11 prototype with no parameters. -/
def HostABI.cParameters (parameters : List String) : String :=
  if parameters.isEmpty then "void" else String.intercalate ", " parameters

def foreignObjectType : Foreign.Param → String
  | .wordIn | .wordOut => "uint64_t"
  | .bufferIn | .bufferOut => "vv_buffer"
  | .readBytes => "vv_bytes"
  | .writeBytes => "vv_mutbytes"

private def foreignParams (params : List Foreign.Param) : String :=
  HostABI.cParameters (params.flatMap fun p => match p with
    | .wordIn | .bufferIn => [foreignObjectType p]
    | .wordOut | .bufferOut => [foreignObjectType p ++ " *"]
    | .readBytes => ["const uint8_t *", "size_t"]
    | .writeBytes => ["uint8_t *", "size_t"])

def foreignPrototype (symbol : String) (params : List Foreign.Param) : String :=
  s!"extern bool {symbol}({foreignParams params});"

def foreignTypeCheck (symbol : String) (params : List Foreign.Param) : String :=
  s!"_Static_assert(_Generic(&{symbol}, bool (*)({foreignParams params}): 1, default: 0), \"incompatible Vive provider {symbol}\");"

end Vive.Values.Native
