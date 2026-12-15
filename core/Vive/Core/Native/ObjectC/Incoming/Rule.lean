-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Incoming.State
import Vive.Core.Native.ObjectC.Locals.Copy

namespace Vive.Core.Native.ObjectC.Incoming
open Machine (Scope)
open C.Objects.Declarations (Registry)
open C.Objects.Arrays (Elements)
open C.Objects.Locals (Block Source)
open Reference.ObjectCodec (Path)

structure ElementsOf (reg : Registry) (ctx : Scope) (e : Elements) (t : ObjectShape) : Prop where
  type_ : ctx.kind e.source.slot = .incoming t false
  physical : ABI.Physical reg e.element t
  width : e.width = t.layout.size
  descriptor : e.count = none

def elements (reg : Registry) (ctx : Scope) (e : Elements) : Option {t // ElementsOf reg ctx e t} := do
  match h : ctx.kind e.source.slot with
  | .incoming t false =>
    let physical ← ABI.physical reg e.element t
    if shape : e.width = t.layout.size ∧ e.count = none then return ⟨t,h,physical.down,shape.1,shape.2⟩
    none
  | _ => none

abbrev unchecked : Block → Bool
  | .sequence t => t.unchecked
  | _ => false

inductive Rule (reg : Registry) (ctx : Scope) : Core.Op → String → String → Block → Prop where
  | window {count : Arg} (shape : ElementsOf reg ctx e t) (out : ctx.kind i = .incoming t false)
      (start : ctx.words.arg first = some a) (len : ctx.words.arg count = some b) :
      Rule reg ctx (.openSlice i e.source.slot first count) y n (.sequence (.window i e a b y n))
  | item (shape : ElementsOf reg ctx e t) (out : ctx.kind i = .incoming t true) (idx : ctx.words.arg j = some a)
      (edge : no = some n ∨ no = none) :
      Rule reg ctx (.borrowCell i e.source.slot j) y n (.sequence (.item i e a y no))
  | copy {x : Source} {place : PlacePath} (via : x.indirect) (ref_ : place.indirect) (from_ : ctx.kind x.slot = .incoming s true)
      (path : Path s place.fieldsRev.reverse t x.offset) (out : ctx.kind i = Locals.target t) (room : i < ctx.vars.length) :
      Rule reg ctx (.scalar i (.project x.slot place)) y n (.copy i x t.layout.size (stage t) y)

def localRule (reg : Registry) (ctx : Scope) (y n : String) :
    (op : Core.Op) → (b : Block) → Option (PLift (Rule reg ctx op y n b))
  | .openSlice d s first len, .sequence (.window i e a b yes no) => do
    let ⟨t,kind⟩ ← elements reg ctx e
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ no = n then
      if shape : ctx.kind i = .incoming t false ∧ ctx.words.arg first = some a ∧ ctx.words.arg len = some b then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact .window kind shape.1 shape.2.1 shape.2.2⟩
    none
  | .borrowCell d s j, .sequence (.item i e a yes no) => do
    let ⟨t,kind⟩ ← elements reg ctx e
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ (no = some n ∨ no = none) then
      if shape : ctx.kind i = .incoming t true ∧ ctx.words.arg j = some a then
        return ⟨by obtain ⟨rfl,rfl,rfl,edge⟩ := h; exact .item kind shape.1 shape.2 edge⟩
    none
  | .scalar d (.project src p),.copy i x width numeric yes => do
    match got : ctx.kind x.slot with
    | .incoming root true =>
      let v ← Locals.path root p.fieldsRev.reverse
      if h : d = i ∧ src = x.slot ∧ width = v.leaf.layout.size ∧ numeric = stage v.leaf ∧ yes = y then
        if ok : x.indirect ∧ p.indirect ∧ v.offset = x.offset ∧ ctx.kind i = Locals.target v.leaf ∧ i < ctx.vars.length then
          return ⟨by
            obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
            exact .copy ok.1 ok.2.1 got (ok.2.2.1 ▸ v.path) ok.2.2.2.1 ok.2.2.2.2⟩
      none
    | _ => none
  | _,_ => none

end Vive.Core.Native.ObjectC.Incoming
