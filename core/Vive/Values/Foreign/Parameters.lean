import Vive.Values.IR.Declarations

namespace Vive.Values.Foreign

/-- Private providers take live words and whole buffer descriptors by value.
    Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut | readBytes | writeBytes
  deriving BEq, Repr

def param (s : Slot) : Param :=
  match s.ty with
  | .buf _ => if s.live then .bufferIn else .bufferOut
  | .bytes => .readBytes
  | .mutbytes => .writeBytes
  | _ => if s.live then .wordIn else .wordOut

end Vive.Values.Foreign
