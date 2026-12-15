-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.ObjectC.Locals.Construction

namespace Vive.Core.Native.ObjectC.Locals
open Analysis.Premises (matches?)
open Machine (Scope)
open C.Objects.Locals (Block)

def reads : ScalarInstr → Option (Nat × PlacePath)
  | .copy src => some (src,plain)
  | .project src path_ => some (src,path_)
  | _ => none

def cellEdge (count : Nat) (index : Arg) (failure : String) : Option String → Bool
  | some label => label == failure
  | none => match index with | .lit i => i.toNat < count | .reg _ => false

inductive Rule (ctx : Scope) : Core.Op → String → String → Block → Prop where
  | move {x : Source} (v : Selection ctx x plain) (dst : ctx.kind i = target v.leaf) :
      Rule ctx (.move x.slot i) y n (.copy i x v.leaf.layout.size (stage v.leaf) y)
  | flag (dst : ctx.kind i = .number .flag) :
      Rule ctx (.scalar i (.boolSet b)) y n (.flag i b y)
  | pack (form : Construction ctx i xs width pieces) : Rule ctx (.pack i xs) y n (.build i width pieces y)
  | fill (form : Construction ctx i (List.replicate count x) width pieces) :
      Rule ctx (.object (.fill i x count)) y n (.build i width pieces y)
  | incoming {x : Source} (from_ : reads expr = some (x.slot,place))
      (src : ctx.kind x.slot = .element t origin) (via : place.indirect ∧ x.indirect)
      (ok : Reference.ObjectCodec.aligned t) (path_ : Reference.ObjectCodec.Path t place.fieldsRev.reverse leaf x.offset)
      (dst : ctx.kind i = target leaf) :
      Rule ctx (.scalar i expr) y n (.copy i x leaf.layout.size (stage leaf) y)
  | copy {x : Source} (from_ : reads expr = some (x.slot,place)) (v : Selection ctx x place) (dst : ctx.kind i = target v.leaf) :
      Rule ctx (.scalar i expr) y n (.copy i x v.leaf.layout.size (stage v.leaf) y)
  | borrow {x : Source} (v : Selection ctx x place) (dst : ctx.kind i = .reference v.leaf) :
      Rule ctx (.borrow i x.slot place) y n (.borrow i x v.leaf.layout.size y)
  | address {x : Source} (direct : x.indirect = false) (whole : x.offset = 0)
      (source : ctx.scalar x.slot t) (dst : ctx.kind i = .reference (.scalar t)) :
      Rule ctx (.borrow i x.slot plain) y n (.borrow i x (ObjectShape.scalar t).layout.size y)

def inspect (ctx : Scope) (y n : String) : (op : Core.Op) → (b : Block) → Option (PLift (Rule ctx op y n b))
  | .move src _,.copy _ x .. => do
    let sel ← select ctx x plain
    if h : src = x.slot then h.symm ▸ matches? _ (Rule.move sel) else none
  | .scalar _ (.boolSet _),.flag .. => matches? _ Rule.flag
  | .pack d fields,.build i width ps yes => do
    if h : d = i ∧ yes = y then
      let made ← construct ctx i fields width ps
      return ⟨by obtain ⟨rfl,rfl⟩ := h; exact .pack made⟩
    else none
  | .object (.fill d src count),.build i width ps yes => do
    if h : d = i ∧ yes = y then
      let made ← construct ctx i (List.replicate count src) width ps
      return ⟨by obtain ⟨rfl,rfl⟩ := h; exact .fill made⟩
    else none
  | .scalar _ expr,.copy _ x .. => do
    let ⟨(src,place),hit⟩ ← (reads expr).attach
    if h : src = x.slot then
      have found : reads expr = some (x.slot,place) := h ▸ hit
      match kind_ : ctx.kind x.slot with
      | .element t _ =>
        let chosen ← path t place.fieldsRev.reverse
        if via : place.indirect ∧ x.indirect ∧ chosen.offset = x.offset ∧ Reference.ObjectCodec.aligned t then
          matches? _ (Rule.incoming found kind_ ⟨via.1,via.2.1⟩ via.2.2.2 (via.2.2.1 ▸ chosen.path))
        else none
      | _ =>
        let sel ← select ctx x place
        matches? _ (Rule.copy found sel)
    else none
  | .borrow d src place,.borrow i x width yes =>
    if h : src = x.slot then h.symm ▸ borrow d place i x width yes else none
  | _,_ => none
where
  borrow d place i (x : Source) width yes :
      Option (PLift (Rule ctx (.borrow d x.slot place) y n (.borrow i x width yes))) := do
    if let some sel := select ctx x place then
      if let some ok := matches? (Block.borrow i x width yes) (Rule.borrow (i := d) (y := y) (n := n) sel) then
        return ok
    match place,dst : ctx.kind d with
    | ⟨false,[]⟩,.reference (.scalar t) =>
      matches? (R := Rule ctx (.borrow d x.slot plain) y n) _ (Rule.address (x := x) (dst := dst))
    | _,_ => none

end Vive.Core.Native.ObjectC.Locals
