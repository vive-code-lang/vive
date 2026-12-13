-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Slots
import Vive.Core.Reference.Library.WordSet.Directory.Operations

/-! The nonempty suffix supplies an in-range encoded link and
    an occupied sparse slot. The two terminal cases read zero
    or observe the zero-capacity metadata owner. -/
namespace Vive.Core.Reference.Library.SetProbe

open Adapter
open WordSet (Directory encode cap_fit)
variable {K : Keys α}
variable {f : Frame}
private def atMeta (f : Frame) (i : Nat) := f.object? i = some (.ref (.atom .meta))
instance (f : Frame) (i) : Decidable (atMeta f i) := inferInstanceAs (Decidable (_ = _))
private theorem held (x : Input K k) (h : atMeta f i) : Directory.Holds ((world K k x).slots f) i x.val.r.dir :=
  .inr ((world K k x).held h)
private theorem arg (x : Input K k) (a : f.number? p=some (.ref .ptr)) :
    readArg ((world K k x).slots f) p = .ok x.val.at_ := (world K k x).arg a

private theorem zero (x : Input K .stop) : x.val.r.dir.links x.val.ptr=0 := by
  have e : x.val.xs=[] := x.property.2
  rw [x.val.walk.head,e]; rfl
private theorem link (x : Input K (.visit b)) : x.val.r.dir.links x.val.ptr=encode x.val.fst := by
  rw [x.val.walk.head,Cursor.begins x.property.1]; rfl
private def load (k : Phase) (f : Frame) (m j i p) (s : atMeta f i) (a : f.number? p=some (.ref .ptr)) :
    Option (Adapter.Effect (world K k) (.load j i p) f m) := match k with
  | .enter => none
  | .empty => some ⟨false,f,m,fun x => Directory.missing (held x s) x.property.1 (arg x a)⟩
  | .stop => some ⟨true,f.set! j (lit 0),m,fun x => by
    have eq : x.val.r.dir.links x.val.ptr=0 := zero x
    dsimp only; rw [Directory.load (held x s) x.val.r.fits x.property.1 (arg x a),eq,Env.put]; rfl⟩
  | .visit _ => some ⟨true,f.set! j (reg .link),m,fun x => by
    have eq : x.val.r.dir.links x.val.ptr=encode x.val.fst := link x
    dsimp only; rw [Directory.load (held x s) x.val.r.fits (Cursor.backed x.property.1) (arg x a),eq,Env.put]; rfl⟩

private theorem borrow {policy : RunPolicy} (x : Input K (.visit b)) (h : f.object? i=some (.ref (.atom .cells)))
    (a : f.number? p=some (.ref .idx)) :
    let e := world K (.visit b) x
    runOp policy (e.slots f) m (.borrowCell j i p) = .ok ⟨true,e.slots (f.set! j (ref .item)),m⟩ := by
  let e := world K (.visit b) x
  have hold : liveAt (e.slots f) i = .ok (.reference (.indexed x.val.r.count x.val.r.cells)) := e.held h
  have addr : readArg (e.slots f) p = .ok x.val.fst.toUInt64 := e.arg a
  obtain ⟨lt,data⟩ := x.val.r.slot _ (Cursor.resident x.property.1)
  have fit := Nat.lt_trans lt (cap_fit x.val.r.fits)
  change runOp policy (e.slots f) m _ = _
  simp only [runOp,addr,hold,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,data,Env.put]
  rfl

def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world K k) op f m) :=
  match k,op with
  | v,.load j i p =>
    if h : atMeta f i ∧ f.number? p=some (.ref .ptr) then load v f m j i p h.1 h.2 else none
  | .empty,.len j i =>
    if h : atMeta f i then some ⟨true,f.set! j (lit 0),m,fun x => by
      have e : x.val.r.dir.cap=0 := x.property.1
      simp only [runOp,(held x h).length,e,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩ else none
  | .visit _,.borrowCell j i p =>
    if h : f.object? i=some (.ref (.atom .cells)) ∧ f.number? p=some (.ref .idx) then
      some ⟨true,f.set! j (ref .item),m,fun x => borrow x h.1 h.2⟩ else none
  | v,op => structured? (env K v) op f m

end Vive.Core.Reference.Library.SetProbe
