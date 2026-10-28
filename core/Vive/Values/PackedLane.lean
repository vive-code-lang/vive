import Vive.Values.IdentityMap

namespace Vive.Values.PackedLane
open Reference Reference.Machine

/-- The mapper shifts its first word by the captured word, masks it and returns. -/
structure Projection (mapper : CheckedProc) where
  shiftNo : Nat
  maskNo : Nat
  shift : mapper.code[0]? = some (.step (.bin .shr 0 (.reg 0) (.reg 1)) 1 shiftNo)
  mask : mapper.code[1]? = some (.step (.bin .band 0 (.reg 0) (.lit 255)) 2 maskNo)
  ret : mapper.code[2]? = some (.ret true)

private def projection? (mapper : CheckedProc) : Option (Projection mapper) := do
  guard mapper.decl.foreignSymbol.isNone
  match sh : (mapper.code[0]? : Option Instr) with
  | some (.step (.bin .shr 0 (.reg 0) (.reg 1)) 1 no) =>
    match mask : (mapper.code[1]? : Option Instr) with
    | some (.step (.bin .band 0 (.reg 0) (.lit 255)) 2 bad) =>
      match last : (mapper.code[2]? : Option Instr) with
      | some (.ret true) => some ⟨no,bad,sh,mask,last⟩
      | _ => none
    | _ => none
  | _ => none

def eligible (s : MapSpec) : Bool :=
  !s.reverseInput && !s.inPlace && s.capture == some .word && s.output == .u8 &&
    2 ≤ s.input.bytes && s.input.bytes ≤ 4

structure Plan (p : Checked) (f : CheckedProc) where
  spec : MapSpec
  canonical : f.decl.byteMap = some spec
  form : eligible spec = true
  mapper : CheckedProc
  resolved : p.procs.find? (·.decl.name == spec.mapper) = some mapper
  projection : Projection mapper
  head : Nat
  body : IdentityMap.Body
  matched : IdentityMap.matchBody f spec head = some body

def analyze (p : Checked) (f : CheckedProc) : Option (Plan p f) := do
  match h : f.decl.byteMap with
  | none => none
  | some spec =>
    if shape : eligible spec then
      match resolved : p.procs.find? (·.decl.name == spec.mapper) with
      | none => none
      | some mapper =>
        let projection ← projection? mapper
        (List.range f.code.size).findSome? fun pc =>
          match matched : IdentityMap.matchBody f spec pc with
          | none => none
          | some body => some ⟨spec,h,shape,mapper,resolved,projection,pc,body,matched⟩
    else none

end Vive.Values.PackedLane
