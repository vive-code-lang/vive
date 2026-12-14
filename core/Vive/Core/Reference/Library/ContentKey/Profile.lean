-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract

/-! The registry selects a record profile by its checked fields.
    The reader still checks every traversal used by the method. -/
namespace Vive.Core.Reference.Library.ContentKey
open Adapter.Raw

inductive Shape where
  | word | owner | record
  deriving BEq

def Shape.structural (s : Shape) := s != .word

def records :=
  "Distinct record keys with an owner followed by a word. Equality compares both the owner's contents and the word. "++
  "Each owner length fits in a word. Key length counts owner words"

def forRecord (key : String) (types : List Ty) (c : Contract) : Contract :=
  { c with read? := fun p q => do
      let r ← p.findRecord? key
      guard ((r.fieldsAt types).map (·.ty) == [.owner,.word])
      c.read? p q }

end Vive.Core.Reference.Library.ContentKey
