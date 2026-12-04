-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Window

/-! Reborrow a contiguous byte range or a row of a signed-pitch
    grid. Each projection checks the requested range relative to its
    actual parent, including a parent returned by an earlier projection. -/
namespace Vive.Core.Reference.Library.Collection

namespace Region
variable {c : Contract} {b : Branch c}
abbrev Site := WindowBorrow Nat Arg
structure Descriptor (f : Frame) (i : Nat) where
  where_ : Region
  get : ∀ {c : Contract} {b : Branch c} (x : Given b), readByteView ((world b x).slots f) i=.ok (where_.view x.val)
def descriptor? (f : Frame) (i : Nat) : Option (Descriptor f i) :=
  match h : f.slot i with
  | some (.atom (.source ⟨.bytes,name⟩)) => some ⟨.source ⟨.bytes,name⟩,fun x => by
    rw [readByteView,Adapter.Structured.live (symbols _ x) h]; rfl⟩
  | some (.atom (.region v)) => some ⟨v,fun x => by rw [readByteView,Adapter.Structured.live (symbols _ x) h]; rfl⟩
  | _ => none
structure Number (f : Frame) (i : Arg) where
  num : Scalar
  get : ∀ {c : Contract} {b : Branch c} (x : Given b), readArg ((world b x).slots f) i=.ok (evaluate x.val num)
def number? (f : Frame) (i : Arg) : Option (Number f i) := do
  let ⟨n,h⟩ ← Adapter.Reader.number f i
  return ⟨Adapter.Formula.get n,fun x => wordValue x h⟩

def apply (s : Slots) (m : Memory) (dst : Nat) : Option ByteView → Effect
  | some v => ⟨true,s.set! dst (some (.byteView v)),m⟩
  | none => ⟨false,s,m⟩
private theorem opened (dst : Nat) (got : readByteView s src=.ok v) (width : readArg s n=.ok w)
    (position : readWindowStart s off v.length.toUInt64 w series=.ok p) :
    runOp pol s m (.openWindow ⟨dst,src,off,n,series⟩)=.ok (apply s m dst (p.bind (fun i => v.window i.toNat w.toNat))) := by
  simp only [runOp,got,width,position,bind,Except.bind,pure,Except.pure]
  cases p.bind (fun i => v.window i.toNat w.toNat) <;> rfl

structure Prepared (f : Frame) (addr : Site) where
  request : Region
  effect : ∀ {c : Contract} {b : Branch c} (x : Given b) pol m,
    runOp pol ((world b x).slots f) m (.openWindow addr) = .ok (apply ((world b x).slots f) m addr.dst (request.borrow x.val))
def prepare? (f : Frame) : (addr : Site) → Option (Prepared f addr)
  | ⟨dst,src,off,n,none⟩ => do
    let v ← descriptor? f src
    let a ← number? f off
    let w ← number? f n
    return ⟨.range v.where_ a.num w.num,fun x _ _ => by
      apply opened dst (v.get x) (w.get x) (p:=some (evaluate x.val a.num))
      rw [readWindowStart,a.get x]; rfl⟩
  | ⟨dst,src,off,n,some ⟨pitch,rows,index⟩⟩ => do
    let v ← descriptor? f src
    let a ← number? f off
    let w ← number? f n
    let p ← number? f pitch
    let h ← number? f rows
    let i ← number? f index
    return ⟨.row v.where_ a.num w.num p.num h.num i.num,fun x _ _ => by
      apply opened dst (v.get x) (w.get x)
      simp only [readWindowStart,a.get x,p.get x,h.get x,i.get x,bind,Except.bind,pure,Except.pure]; rfl⟩

def question : Region → Question
  | .range (.source ⟨.bytes,id⟩) first count => .fits ⟨.bytes,id⟩ first count
  | v => .opens v
theorem ready (w : Region) (r : Input) : w.question.test r = (w.borrow r).isSome := by
  unfold question
  split
  next id a n =>
    let v := Store.bytes (r.store ⟨.bytes,id⟩)
    change decide (index r a+index r n≤v.length)=(v.window (index r a) (index r n)).isSome
    unfold ByteView.window; split <;> simp_all
  next => rfl
def term (w : Region) : Term := .atom (.region w)
private def delivered (w : Region) (f : Frame) (i : Nat) (ok : Bool) :=
  if ok then f.set! i w.term.symbol else f
private theorem borrowed (t : Prepared f addr) (x : Given b) (h : t.request.question.test x.val=ok) :
    runOp pol ((world b x).slots f) m (.openWindow addr) =
      .ok ⟨ok,(world b x).slots (delivered t.request f addr.dst ok),m⟩ := by
  have out : (world b x).value t.request.term.symbol=some (.byteView ((t.request.borrow x.val).getD default)) := rfl
  rw [t.effect,←h,ready]
  cases e : t.request.borrow x.val
  · rfl
  · simp only [apply,Option.isSome,delivered,↓reduceIte,Adapter.Env.put,out,e]; rfl
def effect? (b : Branch c) (addr : Site) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) (.openWindow addr) f m) := do
  let t ← prepare? f addr
  let ⟨ok,h⟩ ← ask b t.request.question
  return ⟨ok,delivered t.request f addr.dst ok,m,fun x => borrowed t x (h x)⟩
end Region

end Vive.Core.Reference.Library.Collection
