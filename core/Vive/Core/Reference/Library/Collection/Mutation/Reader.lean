-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Mutation.Primitive
import Vive.Core.Reference.Library.Collection.Mutation.Shape
import Vive.Core.Reference.Library.Collection.Window

/-! A typed edit in the public decision tree identifies the exact
    record or word moved between symbolic slots. Success supplies
    the new holder and any moved item without altering memory. -/
namespace Vive.Core.Reference.Library.Collection

namespace Mutation
open Adapter (Formula)
variable {c : Contract} {b : Branch c}
theorem lookup {f : Frame} (x : Given b) (h : f.slot i=some t) :
    liveAt ((world b x).slots f) i=.ok ((capture t).value x.val) := by
  rw [Adapter.Structured.live (symbols b x) h,captured]
  exact congrArg Except.ok (valued _ _ t)
private structure Available (w : Wire) (f : Frame) where
  item : Object
  eq : ∀ {c : Contract} {b : Branch c} (x : Given b), w.value ((world b x).slots f)=.ok (item.value x.val)
private def read? (w : Wire) (f : Frame) : Option (Available w f) := match w with
  | .word a => do
    let ⟨v,h⟩ ← Adapter.Reader.number f a
    return ⟨.bits (Formula.get v),fun x => by rw [Wire.value,wordValue x h]; rfl⟩
  | .item i => match h : f.slot i with
    | some t => some ⟨capture t,fun x => lookup x h⟩
    | none => none

structure Prepared (t : Target) (f : Frame) where
  req : Request
  sound : ∀ {c : Contract} {b : Branch c} (x : Given b) (m : Memory),
    runOp (world b x).policy ((world b x).slots f) m t.op=.ok (t.effect (req.result x.val) ((world b x).slots f) m)
def prepare? (t : Target) (f : Frame) : Option (Prepared t f) :=
  match h : f.slot t.holder with
  | none => none
  | some src => do
    let v := capture src
    if shaped_ : shape v = some t.edit.space then
      let ⟨i,pos⟩ ← Adapter.Reader.number f t.position
      let ⟨incoming,found⟩ ← read? t.wire f
      return ⟨⟨t.edit,v,Formula.get i,incoming⟩,fun x _ =>
        t.exact (lookup x h) (shaped _ _ shaped_) (wordValue x pos) (found x)⟩
    else none

def query? (f : Frame) (op : Op) : Option Question := do
  let ⟨t,_⟩ ← target? op
  return .edit (← prepare? t f).req
def installed (t : Target) (d : Request) (f : Frame) :=
  t.output f .vacant d.revised.symbol (if t.edit.shared then d.removed.ref.symbol else d.removed.symbol)
theorem returned (t : Target) (d : Request) (f : Frame) (x : Given b) :
    (world b x).slots (installed t d f) =
      t.output ((world b x).slots f) none (some (d.result x.val).table) (some (if t.edit.shared then (d.result x.val).item.reference else (d.result x.val).item)) := by
  unfold installed Target.output
  cases t.edit <;> simp only [Edit.shared,Bool.false_eq_true,↓reduceIte,Adapter.Env.put] <;> rfl
def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) := do
  let ⟨t,e⟩ ← target? op
  let ⟨d,sound⟩ ← prepare? t f
  let ⟨ok,decision⟩ ← ask b (.edit d)
  let out := if ok then installed t d f else f
  return ⟨ok,out,m,fun x => by
    have same : (d.result x.val).ok=ok := decision x
    dsimp only
    rw [←e,sound x,Target.effect,same]
    unfold out
    cases ok
    · rfl
    · simp [returned]⟩
end Mutation

end Vive.Core.Reference.Library.Collection
