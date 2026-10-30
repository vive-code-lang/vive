namespace Vive.Values

/-- The callback and argument positions supplied by a generated resident worker. -/
structure ResidentCall where
  target : String
  root : Nat
  first : Nat
  count : Nat
  index : Nat
  stateArgs : List Nat
  deriving Repr, Inhabited

end Vive.Values
