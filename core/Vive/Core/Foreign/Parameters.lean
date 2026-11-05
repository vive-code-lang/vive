import Vive.Core.IR.Declarations

namespace Vive.Core.Foreign

/-- Private providers take live words and whole buffer descriptors by value.
    Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut | readBytes | writeBytes
  | recordOut (fields : List String)
  deriving BEq, Repr

/-- A provider may construct a monomorphic record it could pack in its own module.
    These fields are plain words with no storage or loan obligation. -/
def recordOutput? (records : List Record) (d : Proc) (s : Slot) : Option (List String) := do
  let .named name [] := s.ty | none
  guard (d.foreignMode == .localCall && d.isFreshSuccessResult s)
  let r ← records.find? (·.name == name)
  guard (r.canOpenFrom (some d.origin) && r.cases.isEmpty && !r.isResource && r.params.isEmpty &&
    r.anchor.isNone && r.anchorField.isNone && r.pairedFields.isNone &&
    !r.fields.isEmpty && r.fields.all (·.ty == .word))
  return r.fields.map (·.name)

def param (s : Slot) (recordResult : Option (List String) := none) : Param :=
  match s.ty, recordResult with
  | .buf _, _ => if s.live then .bufferIn else .bufferOut
  | .bytes, _ => .readBytes
  | .mutbytes, _ => .writeBytes
  | .named _ _, some fields => .recordOut fields
  | _, _ => if s.live then .wordIn else .wordOut

end Vive.Core.Foreign
