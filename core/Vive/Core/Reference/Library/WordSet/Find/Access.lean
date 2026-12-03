-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Find.Slots
import Vive.Core.Reference.Library.WordSet.Directory.Operations

/-! The nonempty suffix supplies an in-range encoded link and
    an occupied sparse slot. The two terminal cases read zero
    or observe the zero-capacity metadata owner. -/
namespace Vive.Core.Reference.Library.WordSet.Find

open Adapter
variable {f : Frame}
private def atMeta (f : Frame) (i : Nat) := f.object? i = some (.ref (.atom true))
instance (f : Frame) (i) : Decidable (atMeta f i) := inferInstanceAs (Decidable (_ = _))
private theorem held (x : Input k) (h : atMeta f i) : Directory.Holds ((world k x).slots f) i x.val.t.dir :=
  .inr ((world k x).held h)
private theorem arg (x : Input k) (a : f.number? p=some (.ref .ptr)) :
    readArg ((world k x).slots f) p = .ok x.val.at_ := (world k x).arg a

private theorem zero (x : Input .stop) : x.val.t.links x.val.ptr=0 := by
  have e : x.val.xs=[] := x.property.2
  rw [x.val.walk.head,e]; rfl
private theorem link (x : Input (.visit b)) : x.val.t.links x.val.ptr=encode x.val.fst := by
  rw [x.val.walk.head,Cursor.begins x.property.1]; rfl
private def load (k : Phase) (f : Frame) (m j i p) (s : atMeta f i) (a : f.number? p=some (.ref .ptr)) :
    Option (Adapter.Effect (world k) (.load j i p) f m) := match k with
  | .enter => none
  | .empty => some ⟨false,f,m,fun x => Directory.missing (held x s) x.property.1 (arg x a)⟩
  | .stop => some ⟨true,f.set! j (lit 0),m,fun x => by
    have eq : x.val.t.dir.links x.val.ptr=0 := zero x
    dsimp only; rw [Directory.load (held x s) x.val.r.valid.fits x.property.1 (arg x a),eq,Env.put]; rfl⟩
  | .visit _ => some ⟨true,f.set! j (reg .link),m,fun x => by
    have eq : x.val.t.dir.links x.val.ptr=encode x.val.fst := link x
    dsimp only; rw [Directory.load (held x s) x.val.r.valid.fits (Cursor.backed x.property.1) (arg x a),eq,Env.put]; rfl⟩

private theorem borrow (x : Input (.visit b)) (h : f.object? i=some (.ref (.atom false)))
    (a : f.number? p=some (.ref .idx)) :
    let e := world (.visit b) x
    runOp policy (e.slots f) m (.borrowCell j i p) = .ok ⟨true,e.slots (f.set! j (ref .item)),m⟩ := by
  let e := world (.visit b) x
  have hold : WordDeque.Image.Holds (e.slots f) i x.val.t.row := .inr (e.held h)
  have addr : readArg (e.slots f) p = .ok x.val.fst.toUInt64 := e.arg a
  have lt := Cursor.inside x.property.1
  have data : x.val.t.row.cells[x.val.fst.toUInt64.toNat]? = some (some (.word x.val.item)) := by
    have value : x.val.t.row.cell x.val.fst = some x.val.item := x.val.r.valid.cell (Cursor.resident x.property.1)
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt (cap_fit x.val.r.valid.fits)),x.val.t.row.read _ lt,value]; rfl
  dsimp only; rw [hold.borrow addr data,Env.put]; rfl

def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world k) op f m) :=
  match k,op with
  | v,.load j i p =>
    if h : atMeta f i ∧ f.number? p=some (.ref .ptr) then load v f m j i p h.1 h.2 else none
  | .empty,.len j i =>
    if h : atMeta f i then some ⟨true,f.set! j (lit 0),m,fun x => by
      have e : x.val.t.dir.cap=0 := x.property.1
      simp only [runOp,(held x h).length,e,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩ else none
  | .visit _,.borrowCell j i p =>
    if h : f.object? i=some (.ref (.atom false)) ∧ f.number? p=some (.ref .idx) then
      some ⟨true,f.set! j (ref .item),m,fun x => borrow x h.1 h.2⟩ else none
  | v,op => structured? (env v) op f m

end Vive.Core.Reference.Library.WordSet.Find
