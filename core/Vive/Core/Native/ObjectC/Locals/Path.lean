-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Execution
import Vive.Core.Native.ObjectC.Machine.Scope
import Vive.Core.Reference.ObjectCodec.Path

namespace Vive.Core.Native.ObjectC.Locals
open Reference Reference.ObjectCodec
open Machine (Scope)
open C.Objects.Locals (Block)
abbrev Source := C.Objects.Locals.Source

structure Located (s : ObjectShape) (ids : List Nat) where
  leaf : ObjectShape
  offset : Nat
  path : Path s ids leaf offset

def path (s : ObjectShape) : (ids : List Nat) → Option (Located s ids)
  | [] => some ⟨s,0,.root⟩
  | i::rest =>
    match h : (parts s)[i]? with
    | none => none
    | some (t,off) => do
      let last ← path t rest
      return ⟨last.leaf,off+last.offset,.step h last.path⟩

def kind (indirect : Bool) (shape : ObjectShape) :=
  if indirect then Machine.Kind.reference shape else .object shape

def target (s : ObjectShape) := ((stage s).map Machine.Kind.number).getD (.object s)

def body : Machine.Kind → Option ObjectShape
  | .reference s | .object s => some s
  | _ => none

def Parent (ctx : Scope) (x : Source) (s : ObjectShape) :=
  ctx.kind x.slot = kind x.indirect s ∧ aligned s

instance : Decidable (Parent ctx x s) := by unfold Parent; infer_instance

structure Selection (ctx : Scope) (x : Source) (place : PlacePath) where
  root : ObjectShape
  parent : Parent ctx x root
  direct : place.indirect = x.indirect
  leaf : ObjectShape
  path : ObjectCodec.Path root place.fieldsRev.reverse leaf x.offset

def select (ctx : Scope) (x : Source) (p : PlacePath) : Option (Selection ctx x p) := do
  let s ← body (ctx.kind x.slot)
  let chosen ← path s p.fieldsRev.reverse
  if h : Parent ctx x s ∧ p.indirect = x.indirect ∧ chosen.offset = x.offset then
    return ⟨s,h.1,h.2.1,chosen.leaf,h.2.2 ▸ chosen.path⟩
  else none

end Vive.Core.Native.ObjectC.Locals
