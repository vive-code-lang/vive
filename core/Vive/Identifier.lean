namespace Vive.Identifier

/-- ASCII identifier spelling. Vive source also permits hyphens after the first character. -/
@[inline] def valid (name : String) (allowHyphen : Bool := false) : Bool :=
  let first := name.front
  !name.isEmpty && (first.isAlpha || first == '_') && (name.toSubstring.drop 1).all (fun c =>
    c.isAlphanum || c == '_' || (allowHyphen && c == '-'))

end Vive.Identifier
