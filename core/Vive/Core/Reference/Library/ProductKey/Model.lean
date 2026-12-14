-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations

namespace Vive.Core.Reference.Library.ProductKey

structure Field (X : Type) where
  Key : Type
  [content : ContentKey Key]
  [ops : ContentKey.Operations Key]
  project : X → Key

attribute [instance] Field.content Field.ops

namespace Field

def stored (f : Field X) (x : X) := ContentKey.stored (f.project x)
def units (f : Field X) (x : X) := ContentKey.units (f.project x)
def fold (f : Field X) (x : X) := ContentKey.fold (f.project x)
def same (f : Field X) (x y : X) := ContentKey.same (f.project x) (f.project y)
def map (f : Field Y) (g : X → Y) : Field X := ⟨f.Key, fun x => f.project (g x)⟩

end Field

def words (fs : List (Field X)) (x : X) := (fs.map (·.units x)).sum
def hash (fs : List (Field X)) (x : X) (s : UInt64) := fs.foldl (fun t f => f.fold x t) s
def matchAll (fs : List (Field X)) (x y : X) := fs.all (·.same x y)

structure Layout (X : Type) [ContentKey X] where
  fields : List (Field X)
  stored : ∀ x, ContentKey.stored x = Value.record (fields.map (·.stored x))
  fold : ∀ x s, ContentKey.fold x s = hash fields x s
  same : ∀ x y, ContentKey.same x y = matchAll fields x y
  units : ∀ x, ContentKey.units x = words fields x

end Vive.Core.Reference.Library.ProductKey
