-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Window
import ViveProofs.Renderer.Views.Mapping.Call

/-! At a live element index, the scalar path reaches the same
    helper outcome as the packed path, starting with the same
    assembled sample and capture. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory} {t : Locals} {i : Nat}
variable (c : Check find w p) (a : Inputs w s p j) (b : Bounds p j src dst)
variable (span : Window j src dst m) (at_ : Cursor p t i) (more : i < j.size p)

def running (p : Plan) (w : Worker) (s : Slots) (ks : List Saved) := point w s ks p.fallback

def wordAt (p : Plan) (v : ByteView) (m : Memory) (i : Nat) := v.wordAt m (lo p i) p.source

def item (p : Plan) (src : ByteView) (m : Memory) (i : Nat) (t : Locals) :=
  {t with read := (lo p (i+1)).toUInt64,sample := atom (wordAt p src m i)}

include b span more in
theorem input (host : C.ByteIO.Host) : p.load host j m.regions i = some (wordAt p src m i) := by
  have fit := b.fitsRead more
  have represent := offset span.source (by omega : lo p i ≤ src.length)
  change C.Views.Packed.load _ _ _ (lo p i).toUInt64 _ _ = _
  rw [Packed.load span.source span.input (by rw [represent]; exact fit),represent]
  rfl

include c a b span at_ more in
private theorem loadStep : Steps find w s ks 1 (c.route.label 1) t m.regions (c.route.label 2)
    {t with sample := atom (wordAt p src m i)} m.regions := by
  have idx := integer (ByteCopy.reading c.places a.toInputs t)
  unfold ByteCopy.access at idx
  have view := ByteCopy.input c.places a.toInputs t
  have put : putWord w.vars (board w s t) c.route.sample (wordAt p src m i) =
      some (board w s {t with sample := atom (wordAt p src m i)}) := ByteCopy.writeSample c.places.sample a.room t _
  apply ByteCopy.motion c.start.2.1 (by unfold load; split <;> rfl)
  by_cases octet : p.source = .u8
  · have room := b.fitsRead more
    rw [octet] at room
    have hit : lo p i < src.length := room
    have round := offset span.source (Nat.le_of_lt hit)
    have read := span.source.read (span.input.nonempty hit) (by rw [round];exact hit : (lo p i).toUInt64.toNat < src.length)
    rw [round] at read
    have value : (Core.Reference.Library.Bytes.byte m src (lo p i)).toUInt64 = wordAt p src m i := by
      rw [wordAt,octet,Core.Reference.Library.Bytes.load_byte]
    simp [load,octet,Block.eval,C.Views.access,enabled,idx,view,at_.read,read,value,put]
  · have read := input b span more C.Views.Packed.portable
    change C.Views.Packed.load _ _ _ (lo p i).toUInt64 0 p.source = _ at read
    simp [load,octet,Block.eval,C.Views.packed,C.Views.Packed.arg,C.Views.Packed.failure,
      C.Views.Packed.apply,idx,view,at_.read,read,put]

include a b span at_ more in
private theorem loaded : Steps find w s ks p.call p.fallback t m.regions (c.route.label p.call)
    (prepare (item p src m i t) j.cap) m.regions := by
  have begin_ := decideNext (ks:=ks) (m:=m.regions) c a t
  rw [if_pos (at_.more b span more)] at begin_
  let u := {t with sample := atom (wordAt p src m i)}
  have next : {u with read := u.read + p.source.bytes.toUInt64} = item p src m i t := by
    simp [u,item,b.nextRead,at_.read]
  have path := (loadStep (ks:=ks) c a b span at_ more).then_ (advanceRead c a u)
  rw [next] at path
  have get := begin_.then_ <| path.then_ (refresh c a (item p src m i t))
  rw [show p.extra+(1+1)+1 = p.call by unfold Plan.call; omega] at get
  exact get

def answer (c : Check find w p) (j : Job) (src : ByteView) (m : Memory) (i : Nat) :=
  c.method.apply (wordAt p src m i) j.cap

include a b span at_ more in
theorem called : Passage find Packed.portable ((answer c j src m i).steps+(p.call+1))
    (running p w s ks t m.regions)
    ((answer c j src m i).result.elim .undefined (arrived c s ks (item p src m i t) m.regions)) := by
  have path := loaded (ks:=ks) c a b span at_ more
  have call := apply_ (ks:=ks) (m:=m.regions) (x:=wordAt p src m i) c a (item p src m i t) rfl
  have all_ := path.then_ call
  rw [Nat.add_right_comm,Nat.add_assoc] at all_
  exact all_

end ViveProofs.Renderer.Views.Mapping
