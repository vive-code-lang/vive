-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Frames
import Vive.Core.Reference.Library.MapDisjoint.Storage
import Vive.Core.Reference.Library.OwnerKey.Fold

/-! Move an occupied bucket into two vacant stores at the query
    index. The original bucket index travels with the key. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter Sparse.Occupancy
open MapDisjoint (Side)
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] {f : Frame}

def load (b : Bool) (m j i a) (row : f.object? i=some (.atom .scratch))
    (ix : f.number? a=some (.ref .i)) : Adapter.Effect (world K (.visit b)) (.load j i a) f m :=
  ⟨true,f.set! j (reg .marker),m,fun x => by
    let e:=world K (.visit b) x
    have n : readArg (e.slots f) a=.ok x.val.i.toUInt64 := e.arg ix
    have src : readWords (e.slots f) i=.ok (x.val.r.marks x.val.stop).toSubarray := by
      rw [readWords,e.held row];rfl
    have lt:=x.property.2.1
    have small:=Nat.lt_trans lt x.val.r.fit
    have stop : x.val.stop=x.val.r.n:=x.val.toRequest.opened x.property.1
    change runOp _ (e.slots f) _ _=_
    rw [OwnerKey.loadCell src n small,stop,x.val.r.seen lt (Nat.le_refl _),Env.put]
    rfl⟩

def take (m i a j) (row : f.object? i=some (.atom .cells)) (ix : f.number? a=some (.ref .pos)) :
    Adapter.Effect (world K (.visit true)) (.stake i a j) f m :=
  ⟨true,(f.set! i (obj .movedCells)).set! j (.object entry),m,fun x => by
    let c:=x.val
    let e:=world K (.visit true) x
    have bank : readIndexed (e.slots f) i=.ok (total c.current.cells,c.current.cells) := by
      rw [readIndexed,e.held row];rfl
    have n : readArg (e.slots f) a=.ok (c.r.ticket c.i).pos := e.arg ix
    have live : c.current.cells[(c.r.ticket c.i).pos.toNat]?=some (some (c.r.entry c.i)) :=
      c.r.live (c.toRequest.opened x.property.1) x.property.2.1 x.property.2.2
    have removed:=remove live
    have eq : total c.current.cells-1=total (c.current.cells.set! (c.r.ticket c.i).pos.toNat none) := by omega
    change runOp _ (e.slots f) _ _=_
    simp only [runOp,bank,n,live,Env.put,eq,bind,Except.bind,pure,Except.pure];rfl⟩

namespace Store
def data : Side → Data | .keys => .keys | .values => .values
def after : Side → Data | .keys => .movedKeys | .values => .movedValues
def part : Side → Part | .keys => ticket | .values => .atom .payload
def item (c : Cursor K) : Side → Value
  | .keys => (c.r.ticket c.i).encode | .values => c.r.payload c.i

private theorem hole (xs : Array (Option α)) (h : i<xs.size) (e : xs[i]?.join=none) : xs[i]?=some none := by
  rw [Array.getElem?_eq_getElem h] at *
  exact congrArg some e

private theorem write (c : Cursor K) (more : c.i<c.r.n) (s : Side) :
    (s.cells c.current)[c.i]?=some none ∧
    (env c 0).object (.atom (after s))=
      .indexed (s.len c.current+1) ((s.cells c.current).set! c.i (some (item c s))) := by
  obtain ⟨keys,values⟩ := c.r.positions c.i c.i (Nat.le_of_lt more)
  rw [if_neg (by omega)] at keys values
  have size:=c.r.layout c.i
  cases s
  · have vacant : c.current.keys[c.i]?=some none := hole _ (by unfold Cursor.current;rw [size.1];exact more) keys
    refine ⟨by simp [Side.cells,Array.getElem?_map,vacant],?_⟩
    change c.moved.tickets=_
    simp only [Cursor.moved,Input.move,MapDisjoint.Batch.tickets,add vacant,Side.len,Side.cells,item]
    simp [Array.set!_eq_setIfInBounds]
  · have vacant : c.current.values[c.i]?=some none := hole _ (by unfold Cursor.current;rw [size.2.1];exact more) values
    refine ⟨vacant,?_⟩
    change c.moved.resultStore=_
    simp only [Cursor.moved,Input.move,MapDisjoint.Batch.resultStore,add vacant,Side.len,Side.cells,item]

def put (s : Side) (m i a j) (row : f.object? i=some (.atom (data s)))
    (ix : f.number? a=some (.ref .i)) (val : f.object? j=some (part s)) :
    Adapter.Effect (world K (.visit true)) (.sput i a j) f m :=
  ⟨true,(f.set! j .vacant).set! i (obj (after s)),m,fun x => by
    let c:=x.val
    let e:=world K (.visit true) x
    have bank : readIndexed (e.slots f) i=.ok (s.len c.current,s.cells c.current) := by
      rw [readIndexed,e.held row];cases s <;> rfl
    have v : liveAt (e.slots f) j=.ok (item c s) := by rw [e.held val];cases s <;> rfl
    have n : readArg (e.slots f) a=.ok c.i.toUInt64 := e.arg ix
    have small : c.i.toUInt64.toNat=c.i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans x.property.2.1 c.r.fit)
    obtain ⟨vacant,updated⟩:=write c x.property.2.1 s
    change runOp _ (e.slots f) _ _=_
    simp only [runOp,bank,n,small,vacant,v,Env.put,bind,Except.bind,pure,Except.pure]
    rw [←updated];rfl⟩
end Store
end Vive.Core.Reference.Library.WordMap.Disjoint
