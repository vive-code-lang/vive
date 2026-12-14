-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Slots

/-! Each rehashed key prepends its output index to the new
    bucket. Both metadata stores have in-bounds addresses in
    the new directory, even when the old bucket collided. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
variable (K) in
abbrev Live (d : Bool) := Point K d .word
variable (K) in
abbrev live (d : Bool) := scan K (Kind.word (d:=d))
variable {f : Frame}
private theorem pos (x : Live K d) : x.val.head.backed x.val.acc.cap :=
  bucket_lt x.val.valid.valid.fits (Nat.zero_lt_of_lt (x.val.spare (picked x))) _
private theorem slot (x : Live K d) : Addr.backed x.val.acc.cap (.link (Supply.index x.val.acc)) := by
  rw [x.val.index]; exact x.val.spare (picked x)
private theorem at_ (x : Live K d) (h : f.object? i=some .dir) :
    liveAt ((live K d x).slots f) i=.ok x.val.acc.dir.owner := (live K d x).held h
private theorem head (x : Live K d) (h : f.number? a=some (.ref .head)) :
    readArg ((live K d x).slots f) a=.ok (x.val.head.offset x.val.acc.cap).toUInt64 := (live K d x).arg h
private def number (d : Bool) := if d then Mark.inc else .add
private theorem link (x : Live K d) (h : f.number? a=some (.ref (number d))) :
    readArg ((live K d x).slots f) a=.ok (encode (Supply.index x.val.acc)) := by
  rw [x.val.index,(live K d x).arg h]
  cases d
  · rfl
  · rw [(x.val.full rfl).2.1]; rfl
private theorem follow (x : Live K d) (h : f.number? a=some (.ref .addr)) :
    readArg ((live K d x).slots f) a=.ok (dirs x.val.acc.cap+Supply.index x.val.acc).toUInt64 := by
  rw [x.val.index]; exact (live K d x).arg h
private theorem get (x : Live K d) (h : f.object? i=some .dir) (a : f.number? p=some (.ref .head)) :
    let e := live K d x
    runOp policy (e.slots f) m (.load j i p)=.ok ⟨true,e.slots (f.set! j (reg .follow)),m⟩ := by
  dsimp only
  rw [Directory.load (.inl (at_ x h)) x.val.valid.valid.fits (pos x) (head x a),Env.put]; rfl
private theorem put (x : Live K d) (h : f.object? i=some .dir) (a : f.number? p=some (.ref .head))
    (b : f.number? q=some (.ref (number d))) :
    let e := live K d x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (obj .head)),m⟩ := by
  dsimp only
  rw [Directory.store (at_ x h) x.val.valid.valid.fits (pos x) (head x a) (link x b),Env.put]; rfl
private theorem save (x : Live K d) (h : f.object? i=some .head) (a : f.number? p=some (.ref .addr))
    (b : f.number? q=some (.ref .follow)) :
    let e := live K d x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (obj .meta)),m⟩ := by
  let u := Supply.newHead x.val.acc x.val.key
  have own : liveAt ((live K d x).slots f) i=.ok u.owner := (live K d x).held h
  have v := Directory.store (m:=m) (policy:=policy) (p:=.link (Supply.index x.val.acc)) own x.val.valid.valid.fits (slot x)
    (follow x a) ((live K d x).arg b)
  dsimp only; rw [v,Env.put]; rfl

def store? (d : Bool) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (live K d) op f m) :=
  match op with
  | .load j i p =>
    if h : f.object? i=some .dir ∧ f.number? p=some (.ref .head) then
      some ⟨true,f.set! j (reg .follow),m,fun x => get x h.1 h.2⟩ else none
  | .store i p q =>
    if h : f.object? i=some .dir ∧ f.number? p=some (.ref .head) ∧ f.number? q=some (.ref (number d)) then
      some ⟨true,f.set! i (obj .head),m,fun x => put x h.1 h.2.1 h.2.2⟩
    else if h : f.object? i=some .head ∧ f.number? p=some (.ref .addr) ∧ f.number? q=some (.ref .follow) then
      some ⟨true,f.set! i (obj .meta),m,fun x => save x h.1 h.2.1 h.2.2⟩ else none
  | _ => none

end Vive.Core.Reference.Library.WordSet.Rehash
