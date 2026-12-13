-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Slots

/-! A shrinking loop takes each deleted resident exactly once. A
    growing loop puts the chosen item in each reserved vacancy.
    Both primitives advance the same logical gap endpoint. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

private def metrics (k : Kind) (s : Phase) : Image.Metrics (values (α:=α) k s) .original α :=
  ⟨fun x => (request k s x).deq.image,.ref .len,.ref .oldCap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def prepared (t : Path) : Image.Metrics (values (α:=α) .resize (.start t)) .prepared α :=
  ⟨fun x => (reserve x.val).deq.image,.ref .len,.ref .cap,fun _ => rfl,fun x => by
    change x.val.deq.items.length.toUInt64 = (reserve x.val).deq.items.length.toUInt64
    rw [before],fun _ => rfl⟩

private abbrev Active (α : Type) [Resident α] (k : Kind) (t : Step) := Input α k (.loop t)
private abbrev world (k : Kind) (t : Step) := env (α:=α) k (.loop t)
private theorem held (x : Active α k t) (h : f.object? i = some (.atom .cur)) :
    Image.Holds ((world k t x).slots f) i (x.val.gap x.val.i) :=
  .inl ((world k t x).held h)
private theorem position (x : Active α k t) (h : f.number? a = some (.ref .pos)) :
    Image.Address ((world k t x).slots f) a (x.val.r.deq.pos x.val.i) :=
  ⟨_,(world k t x).arg h,x.val.r.valid.physical_word x.val.bounded⟩

private def removed (f : Frame) (i j) := (f.set! i (obj .next)).set! j (obj .item)
private theorem take (x : Active α .cut t) (f : Frame) (h : f.object? i = some (.atom .cur)) (p : f.number? a = some (.ref .pos)) :
    runOp policy ((world .cut t x).slots f) m (.stake i a j) = .ok ⟨true,(world .cut t x).slots (removed f i j),m⟩ := by
  let r := x.val
  have v := r.r.valid
  have cap := v.position r.bounded
  have slot : Image.Holds _ i (r.r.deq.gapAt r.first r.i) := held x h
  rw [slot.take (position x p) cap (v.gap_next r.live),v.open_gap r.begins r.live,removed,Env.put,Env.put]; rfl

private theorem dropItem (x : Active α .cut t) (f : Frame) (h : f[i]? = some (obj .item)) :
    let e := world .cut t x
    runOp policy (e.slots f) (e.memory 0) (.drop i) = .ok ⟨true,e.slots (f.set! i .vacant),e.memory 1⟩ := by
  let e := world .cut t x
  have live : liveAt (e.slots f) i = .ok (Resident.value (x.val.r.deq.get x.val.i)) := e.live h rfl
  dsimp only
  rw [runOp,live,Env.put]; rfl

private def added (f : Frame) (i j) := (f.set! j .vacant).set! i (obj .next)
private theorem put (x : Active α .resize t) (f : Frame) (h : f.object? i = some (.atom .cur))
    (p : f.number? a = some (.ref .pos)) (v : f[j]? = some (seed α)) :
    runOp policy ((world .resize t x).slots f) m (.sput i a j) = .ok ⟨true,(world .resize t x).slots (added f i j),m⟩ := by
  let r := x.val
  have ok := r.r.valid
  have slot : Image.Holds _ i (r.r.deq.gapAt r.i r.r.deq.len) := held x h
  have live : liveAt ((world .resize t x).slots f) j = .ok (Resident.value (r.r.deq.get r.i)) := by
    rw [r.fills rfl _ r.begins r.live]
    exact (world .resize t x).live v (seed_value x)
  rw [slot.put (position x p) (ok.position r.bounded) (ok.gap_empty r.live r.bounded) live,
    ok.fill_gap r.live (Nat.le_refl _),added,Env.put,Env.put]; rfl

private def changing (k : Kind) (s : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) k s) op f m) :=
  match k,s,op with
  | .resize,.start t,op => (prepared t).effect? op f m
  | .cut,.loop _,.stake i a j =>
    if h : f.object? i = some (.atom .cur) ∧ f.number? a = some (.ref .pos) then
      some ⟨true,removed f i j,m,fun x => take x f h.1 h.2⟩ else none
  | .cut,.loop _,.drop i =>
    if h : m = 0 ∧ f[i]? = some (obj .item) then
      some ⟨true,f.set! i .vacant,1,fun x => by rw [h.1]; exact dropItem x f h.2⟩ else none
  | .resize,.loop _,.sput i a j =>
    if h : f.object? i = some (.atom .cur) ∧ f.number? a = some (.ref .pos) ∧ f[j]? = some (seed α) then
      some ⟨true,added f i j,m,fun x => put x f h.1 h.2.1 h.2.2⟩ else none
  | _,_,_ => none

def primitive (k : Kind) (s : Phase) (op : Op) (f : Frame) (m : Nat) :=
  changing (α:=α) k s op f m <|> (metrics k s).effect? op f m <|> structured? (values k s) op f m

end Resize

end Vive.Core.Reference.Library.WordDeque
