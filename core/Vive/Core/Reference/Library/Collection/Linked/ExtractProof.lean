-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Extract
import Vive.Core.Reference.Library.Collection.Linked.Insert

/-! The extracted item has already left the table. Discarding its
    visitor relinks its neighbors and retires the vacant handle,
    yielding the scan at the logical successor. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Extract
def build := Handle.transfer Code.list (tuple [Code.cursor Code.list Code.head])
def recover := Handle.transfer (Code.scan true) Code.list
def source (s : Held) := (s.give default).toReturn.context ⟨0,0,0⟩
def encode (s : Held) := (source s).input
def args := [some Code.cur,none]
def out (m : Code.Image) (next : Scalar) :=
  tuple [Code.cursor ({m with free:=Code.current} : Code.Image).pack next]
def deliver (p : Code.Image × Scalar) := success [none,some (out p.1 p.2)]
def unlink : Contract :=
  ⟨args,.branch (.cmp .eq Code.current 0) Reachable.impossible (Stages.finish (Code.unlink Code.current) deliver)⟩
theorem make_eq (s : Full) : build.spec s.input=make s := by
  unfold make Scan.value start; rw [←s.represents.front]; rfl
theorem close_eq (s : Scan) : recover.spec s.input=close s := by
  have eq : value s.input (Code.scan true)=s.value := by
    change Value.record [point s.arena (focus s.prior s.todo).handle]=s.value
    rw [current]; rfl
  unfold close; rw [←eq]; rfl
private theorem detach (s : Held) :
    Stages.Continues (encode s) (Code.unlink Code.current) (fun pair =>
      Frame (source s) {pair.1 with free:=Code.current} (s.arena.release s.node) ∧
      evaluate (encode s) pair.2=first s.todo) := by
  let c := source s
  let p := last s.prior
  let q := first s.todo
  have pos : evaluate c.input Code.current=s.node.id := rfl
  obtain ⟨left,focus,right⟩ := (Arena.join _ _).mp s.live.chain
  have len : c.arena.links.size=s.arena.links.size := rfl
  have prev : c.arena.near s.node.id true=some p := s.selected.before
  have next : c.arena.near s.node.id false=some q := s.selected.after
  have lv := Arena.endpoint_same (Arena.tailFits left) len
  have rv := Arena.endpoint_same (Arena.headFits right) len
  have run := Frame.detach pos (s.selected.fits.same len) prev next lv rv
  obtain ⟨⟨m,k⟩,eq,bound,id⟩ := run
  have top : evaluate c.input m.top=s.arena.top := by
    simpa [Arena.detach,Arena.write,show c.arena.top=s.arena.top from rfl] using bound.top
  have out := Frame.directory bound top pos
  have value_ : (c.arena.detach p s.node.id q).directory s.arena.top s.node.id=s.arena.release s.node := by
    rw [Arena.expose s.selected]
    change ((((s.arena.set s.node.id none).connect p q).write _ _ _).directory _ _)=_
    rw [←Arena.commute]; rfl
  rw [value_] at out
  exact ⟨(m,k),eq,out,id⟩
theorem removed (s : Held) : unlink.spec (encode s)=remove s := by
  have pos : evaluate (source s).input Code.current=s.node.id := rfl
  rw [unlink,Construction.conditional,encode,Context.isZero,pos,if_neg (by simp [s.selected.valid.1])]
  apply (detach s).publish
  rintro ⟨m,next⟩ ⟨h,p⟩
  have expected : value (encode s) (out m next)=s.dropped.value := by
    change Value.record [value (source s).input (Code.cursor ({m with free:=Code.current} : Code.Image).pack next)]=_
    change evaluate (source s).input next=_ at p
    rw [Context.cursor,h.pack,p]; rfl
  unfold remove; rw [←expected]; rfl
def certify? := Reachable.certify? unlink encode remove removed (fun _ => rfl)
end Extract
end Linked

end Vive.Core.Reference.Library.Collection
