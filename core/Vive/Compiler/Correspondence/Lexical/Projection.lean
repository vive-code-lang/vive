-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Alternatives

/-! Project and replace a complete field at the offset determined by
    the declaration order. A projection derives its width from the
    field's logical type. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Projection where
  offset : Nat
  shape : Shape
  deriving Inhabited

namespace Projection

def get (p : Projection) (xs : Packet α) := (xs.drop p.offset).take p.shape.width

def set (p : Projection) (xs ys : Packet α) := xs.take p.offset ++ ys ++ xs.drop (p.offset+p.shape.width)

@[simp] theorem map_get (p : Projection) (f : α → β) (xs : Packet α) :
    (p.get xs).map f = p.get (xs.map f) := by simp [get]

@[simp] theorem map_set (p : Projection) (f : α → β) (xs ys : Packet α) :
    (p.set xs ys).map f = p.set (xs.map f) (ys.map f) := by simp [set]

theorem focuses (p : Projection) (front field suffix : Packet α)
    (start : p.offset = front.length) (size : field.length = p.shape.width) :
    get p (front ++ field ++ suffix) = field ∧
      set p (front ++ field ++ suffix) update = front ++ update ++ suffix := by
  simp [get,set,start,←size,List.append_assoc,List.drop_append]

def parts (offset : Nat) : List Shape → List Projection
  | [] => []
  | s::ss => ⟨offset,s⟩ :: parts (offset+s.width) ss

def fields (t : Surface.TypeEnv) (ty : Surface.Ty) : Except String (List (String × Projection)) := do
  let fs := (t.fields ty).toList
  let shapes ← fs.mapM (Shape.read t ∘ Prod.snd)
  return (fs.map Prod.fst).zip (parts 0 shapes)

def field (t : Surface.TypeEnv) (ty : Surface.Ty) (name : String) : Except String Projection := do
  let ps ← fields t ty
  (ps.lookup name).elim (.error s!"missing field '{name}' of {ty.spelling}") .ok

end Projection

end Vive.Compiler.Correspondence.Lexical
