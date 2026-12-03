namespace Vive.Core

/-- The callback and argument positions supplied by a generated resident worker. -/
structure ResidentCall where
  target : String
  root : Nat
  /-- A mutable child supplies a start and count. Sparse slots use an absolute index. -/
  window : Option (Nat × Nat)
  index : Nat
  stateArgs : List Nat
  deriving Repr, Inhabited

end Vive.Core
