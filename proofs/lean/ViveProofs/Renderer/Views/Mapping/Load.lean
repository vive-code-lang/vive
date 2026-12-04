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

def item (p : Plan) (src : ByteView) (m : Memory) (i : Nat) (t : Locals) (last : Option Value) :=
  fetching t (lo p (i+1)) (wordAt p src m i) last

include b span more in
theorem input (host : C.ByteIO.Host) : p.load host j m.regions i = some (wordAt p src m i) := by
  have fit := b.fitsRead more
  have represent := offset span.source (by omega : lo p i ≤ src.length)
  change C.Views.Packed.load _ _ _ (lo p i).toUInt64 _ _ = _
  rw [Packed.load span.source span.input (by rw [represent]; exact fit),represent]
  rfl

include a b span at_ more in
private theorem loaded : ∃ last, coincides p.source.bytes (wordAt p src m i) last ∧ Steps find w s ks p.call p.fallback t m.regions (c.route.label p.call)
    (prepare (item p src m i t last) j.cap) m.regions := by
  have lt := at_.more b span more
  have begin_ := decideNext (ks:=ks) (m:=m.regions) c a t
  rw [if_pos lt] at begin_
  let t₀ := {t with sample := atom 0}
  obtain ⟨last,eq,read⟩ := readField (ks:=ks) c a t₀ span.source span.input (b.fitsRead more) rfl at_.read
  let u := item p src m i t last
  rw [←b.nextRead] at read
  change Steps find w s ks _ _ t₀ _ _ u _ at read
  refine ⟨last,eq,?_⟩
  have get := begin_.then_ <| (clear c a t).then_ <| read.then_ (refresh c a u)
  rw [show p.extra+4*p.source.bytes+1+1 = p.call by unfold Plan.call readLane; omega] at get
  exact get

def answer (c : Check find w p) (j : Job) (src : ByteView) (m : Memory) (i : Nat) :=
  c.method.apply (wordAt p src m i) j.cap

include a b span at_ more in
theorem called : ∃ last, coincides p.source.bytes (wordAt p src m i) last ∧ Passage find Packed.portable ((answer c j src m i).steps+(p.call+1))
    (running p w s ks t m.regions)
    ((answer c j src m i).result.elim .undefined (arrived c s ks (item p src m i t last) m.regions)) := by
  obtain ⟨last,eq,path⟩ := loaded (ks:=ks) c a b span at_ more
  let u := item p src m i t last
  have call := apply_ (ks:=ks) (m:=m.regions) (x:=wordAt p src m i) c a u rfl
  refine ⟨last,eq,?_⟩
  have all_ := path.then_ call
  rw [Nat.add_right_comm, Nat.add_assoc] at all_
  exact all_

end ViveProofs.Renderer.Views.Mapping
