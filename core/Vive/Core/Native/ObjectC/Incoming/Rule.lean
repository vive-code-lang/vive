-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Incoming.State
import Vive.Core.Native.ObjectC.Locals.Copy

namespace Vive.Core.Native.ObjectC.Incoming
open Analysis (Premises)
open Analysis.Premises (matches?)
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
    Premises.witness? (ElementsOf.mk h physical.down)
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
  | .openSlice _ src .., .sequence (.window _ e a b ..) => do
    let ⟨_,kind⟩ ← elements reg ctx e
    if h : src = e.source.slot then h.symm ▸ matches? _ (Rule.window (a := a) (b := b) kind)
    else none
  | .borrowCell _ src _, .sequence (.item _ e a _ no) => do
    let ⟨_,kind⟩ ← elements reg ctx e
    if h : src = e.source.slot then h.symm ▸ matches? _ (Rule.item (a := a) (no := no) kind)
    else none
  | .scalar _ (.project src p),.copy _ x .. => do
    match got : ctx.kind x.slot with
    | .incoming root true =>
      let v ← Locals.path root p.fieldsRev.reverse
      if h : src = x.slot ∧ x.indirect ∧ p.indirect ∧ v.offset = x.offset then
        h.1.symm ▸ matches? _ (Rule.copy h.2.1 h.2.2.1 got (h.2.2.2 ▸ v.path))
      else none
    | _ => none
  | _,_ => none

end Vive.Core.Native.ObjectC.Incoming
