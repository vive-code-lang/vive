namespace Vive.Identifier

/-- ASCII identifier spelling. Vive source also permits hyphens after the first character. -/
@[inline] def valid (name : String) (allowHyphen : Bool := false) : Bool :=
  let first := name.front
  !name.isEmpty && (first.isAlpha || first == '_') && (name.toSubstring.drop 1).all (fun c =>
    c.isAlphanum || c == '_' || (allowHyphen && c == '-'))

/-- Injective C identifier component for package, type and instance names. -/
def component (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isAlphanum && c.toNat < 128 then out := out.push c
    else out := out ++ "_" ++ String.mk (Nat.toDigits 16 c.toNat) ++ "_"
  return s!"{out.length}_{out}"

end Vive.Identifier
