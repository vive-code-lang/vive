-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Decisions

/-! Track the sole data allocation and the shared root through each segment of the protocol. The heap while unlocked identifies the installed word. A successful edit transfers custody to the current actor, changes the contents at the same address and restores the descriptor under the mutex. -/
namespace Vive.C.Sync.Lock

def stored (h : Heap) (x : Keys) (n : UInt64) := h.write x.data (some (some n))
def installed (h : Heap) (x : Keys) (n : UInt64) := (stored h x n).exchange x.lock (some (held x.data))
def releasedAt (h : Heap) (x : Keys) (n : UInt64) := (stored h x n).exchange x.lock (some (sole x.data))

variable {h : Heap} {x : Keys} {c : Config} {n v w : UInt64} {actor : Nat} (lib : Library header text)
include lib

theorem allocate (room : Room h x) :
    Chain header text h actor h (values c n x).allocation (stored h x c.initial) := by
  let b := h.write x.data (some none)
  have a : Fires header text h actor h ⟨.init,.buffer (empty x.data)⟩ b :=
    fun _ choice => ⟨_,allocated lib choice room.1 room.2⟩
  have w : Fires header text h actor b ⟨.put (empty x.data) c.initial,.buffer (full x.data)⟩ (stored h x c.initial) := by
    intro e _
    have put := written (e := e) (h := b) (header := header) (text := text) (val := c.initial) (Heap.written h)
    simp only [b,Heap.overwrite] at put
    exact ⟨_,put⟩
  exact .cons a w.once

theorem recover (room : Room h x) :
    Chain header text h actor (stored h x w) ((values c n x).release w) h := by
  have v : (stored h x w).cells x.data = some (some w) := Heap.written _
  have read_ : Fires header text h actor (stored h x w) ⟨.take (full x.data),.item (empty x.data) w⟩ (stored h x w) :=
    fun _ _ => ⟨_,popped v⟩
  have drop : Fires header text h actor (stored h x w) ⟨.free (empty x.data),.buffer vacant⟩ h := by
    intro e _
    have free := deallocated (e := e) lib room.2 v
    simp only [stored,Heap.overwrite,Heap.restore room.1] at free
    exact ⟨_,free⟩
  exact .cons read_ drop.once

theorem failed (room : Room h x) :
    Chain header text h actor h (values c n x).refused h := by
  let k := stored h x c.initial
  have op : Fires header text h actor k ⟨.create (full x.data),.refused⟩ k := fun _ setup => refused lib setup.1 setup.2
  exact ((allocate lib room).append op.once).append (recover lib room)

theorem begin_ (room : Room h x) (available : Open h x) :
    Chain header text h actor h (values c n x).creation (installed h x c.initial) := by
  have op : Fires header text h actor (stored h x c.initial) ⟨.create (full x.data),.id x.lock⟩ (installed h x c.initial) :=
    fun _ choice => created lib available.1 available.2 choice.1 choice.2
  exact (allocate lib room).append op.once

theorem busy : Fires header text h actor (installed h x v) ((values c n x).busy wait) (installed h x v) :=
  fun _ choice => denied (ptr := x.data) lib (Heap.put _) choice

theorem update : Chain header text h actor (installed h x v) ((values c n x).update wait v w) (installed h x w) := by
  let in_ := installed h x v
  let locked := in_.exchange x.lock (some (held x.data (some actor)))
  let changed := locked.write x.data (some (some w))
  have lock : Fires header text h actor in_ ⟨.lock x.lock wait,.buffer (full x.data)⟩ locked :=
    fun _ opt => acquired lib (Heap.put _) opt.1 opt.2
  have saved : locked.cells x.data = some (some v) := Heap.written _
  have read_ : Fires header text h actor locked ⟨.take (full x.data),.item (empty x.data) v⟩ locked := fun _ _ => ⟨_,popped saved⟩
  have write : Fires header text h actor locked ⟨.put (empty x.data) w,.buffer (full x.data)⟩ changed := fun _ _ => ⟨_,written saved⟩
  have after_ : changed.exchange x.lock (some (held x.data)) = installed h x w := by
    simp [changed,locked,in_,installed,stored,Heap.commute]
  have unlock : Fires header text h actor changed ⟨.unlock x.lock (full x.data),.ack⟩ (installed h x w) := by
    rw [←after_]
    exact fun _ opt => unlocked lib (Heap.put _) opt
  exact .cons lock (.cons read_ (.cons write unlock.once))

theorem dropShare : Fires header text h actor (installed h x v) ⟨.release x.lock,.ack⟩ (releasedAt h x v) := by
  have after_ : (installed h x v).exchange x.lock (some (sole x.data)) = releasedAt h x v := by simp [installed,releasedAt]
  rw [←after_]
  exact fun _ _ => released lib (Heap.put _)

theorem stale : Fires header text h actor (releasedAt h x v) (values c n x).stale (releasedAt h x v) :=
  fun _ opt => delayed (ptr := x.data) lib (Heap.put _) opt

theorem last (available : Open h x) :
    Fires header text h actor (releasedAt h x v) ⟨.close x.lock,.buffer (full x.data)⟩ (stored h x v) := by
  have empty_ : (stored h x v).shared x.lock = none := available.1
  have end_ : (releasedAt h x v).exchange x.lock none = stored h x v := by simp [releasedAt,Heap.recover empty_]
  rw [←end_]
  exact fun _ opt => closed lib (Heap.put _) opt

end Vive.C.Sync.Lock
