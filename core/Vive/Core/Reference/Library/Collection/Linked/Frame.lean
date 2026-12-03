-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Image

/-! An arena image agrees with its mathematical arena through
    pointer reads, sentinel handling, reciprocal link writes
    and sparse slot transfers. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Stages
variable {r : Context} {a : Arena} {m : Code.Image}
theorem normalize (r : Context) (n : Scalar) (b : Bool) :
    index r.input (Code.offset n b)=index r.input (Code.address n b) := by
  cases b
  · rfl
  · have z : evaluate r.input (0:Scalar)=0 := rfl
    simp [index,Code.offset,Code.address,z]
theorem pointer (h : valid (evaluate r.input n)) (b : Bool) :
    evaluate r.input (Code.pointer n b) = (r.arena.near (evaluate r.input n) b).getD 0 := by
  rw [←Context.near r h]
  change ((r.arena.links.toSubarray[index r.input (Code.offset n b)]?).getD 0)=_
  rw [normalize]; rfl
theorem read (p : evaluate r.input n=h) (ok : valid h) (val : r.arena.near h b=some v) :
    Continues r.input (Code.neighbor n b) (fun k => evaluate r.input k=v) := by
  have valid : Linked.valid (evaluate r.input n) := by rw [p]; exact ok
  apply checked
  · change decide (index r.input (Code.offset n b)+1 ≤ r.arena.links.size)=true
    rw [normalize,Context.address r valid,p]; exact decide_eq_true (Arena.exists_link val)
  · rw [pointer valid,p,val]; rfl

namespace Frame
abbrev path (r : Context) (m : Work Code.Image) (a : Arena) := Continues r.input m (fun x => Frame r x a)
private theorem changed (h : Frame r m a) (p : evaluate r.input n=i) (v : evaluate r.input x=u) (fit : a.Fits i) (b : Bool) :
    (Code.writeOp m n b x).result r.input=Mutation.return_ (.owner a.id (a.links.set! (addr i b) u)) := by
  have pos : valid (evaluate r.input n) := by rw [p]; exact fit.valid
  have inside : ¬addr i b≥a.links.size := Nat.not_le_of_gt (fit.space b)
  simp only [Code.writeOp,Mutation.Request.result,captured,h.ptr,normalize,Context.address r pos,p,Object.value,v,
    Mutation.Edit.perform,inside,↓reduceIte]
theorem write (h : Frame r m a) (p : evaluate r.input n=i) (v : evaluate r.input x=u) (fit : a.Fits i) (b : Bool) :
    path r (Code.write m n b x) (a.write i b u) := by
  have act := changed h p v fit b
  apply checked
  · exact congrArg Mutation.Update.ok act
  · exact ⟨h.rows,congrArg Mutation.Update.table act,h.front,h.back,h.top,h.free⟩
theorem redirect (h : Frame r m a) (p : evaluate r.input n=i) (v : evaluate r.input x=u) (fit : a.endPoint i) (b : Bool) :
    path r (Code.redirect m n b x) (a.connectEnd i b u) := by
  by_cases z : i=0
  · apply true_ (by rw [Context.isZero,p,z]; decide)
    rw [Arena.connectEnd,if_pos z]
    cases b
    · exact supplied ⟨h.rows,h.ptr,v,h.back,h.top,h.free⟩
    · exact supplied ⟨h.rows,h.ptr,h.front,v,h.top,h.free⟩
  · apply false_ (by rw [Context.isZero,p]; exact decide_eq_false z)
    rw [Arena.connectEnd,if_neg z]
    exact write h p v (fit z) b
theorem connect (h : Frame r m a) (e : evaluate r.input l=p) (f : evaluate r.input k=q) (left : a.endPoint p) (right : a.endPoint q) :
    path r (Code.connect m l k) (a.connect p q) :=
  (redirect h e f left false).then_ (fun _ v => redirect v f e (Arena.endpoint_same right (Arena.link_count ..)) true)
theorem directory {top : Scalar} (h : Frame r m a) (t : evaluate r.input top=i) (v : evaluate r.input vacant=j) :
    Frame r {m with top,free:=vacant} (a.directory i j) := ⟨h.rows,h.ptr,h.front,h.back,t,v⟩

theorem vacate {x : Node} (h : Frame r m a) (p : evaluate r.input n=x.id) (live : Resident a x) :
    Continues r.input (Code.vacate m n) (fun res => Frame r res.1 (a.erase x) ∧ value r.input res.2=x.item) := by
  let req := Mutation.Request.mk .vacate (capture m.data) (n-1) (.bits 0)
  have pos : evaluate r.input n ≠ 0 := by rw [p]; exact positive live
  have less : a.count-1=(a.erase x).count := by have := removed live; omega
  have act : req.result r.input = Mutation.return_ (backing (a.erase x)) x.item := by
    simp only [req,Mutation.Request.result,captured,h.rows,Context.position r pos,p,Mutation.Edit.perform,
      backing,occupied live,Option.join,Option.bind,less]; rfl
  exact checked (congrArg Mutation.Update.ok act)
    ⟨⟨congrArg Mutation.Update.table act,h.ptr,h.front,h.back,h.top,h.free⟩,congrArg Mutation.Update.item act⟩
theorem occupy (h : Frame r m a) (p : evaluate r.input n=i) (nz : i≠0) (spare : a.rows[slot i]?=some none) :
    path r (Code.occupy m n) (a.set i (some r.incoming)) := by
  let req := Mutation.Request.mk .occupy (capture m.data) (n-1) (capture Code.incoming)
  have pos : evaluate r.input n ≠ 0 := by rw [p]; exact nz
  have more : (a.set i (some r.incoming)).count=a.count+1 := Sparse.Occupancy.add spare r.incoming
  have act : req.result r.input = Mutation.return_ (backing (a.set i (some r.incoming))) := by
    simp only [req,Mutation.Request.result,captured,h.rows,Context.position r pos,p,Mutation.Edit.perform,
      backing,spare,Context.consume,more]; rfl
  exact checked (congrArg Mutation.Update.ok act)
    ⟨congrArg Mutation.Update.table act,h.ptr,h.front,h.back,h.top,h.free⟩
end Frame
end Linked

end Vive.Core.Reference.Library.Collection
