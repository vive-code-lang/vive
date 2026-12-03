-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Storage

/-! Writing, removing and moving a word update the corresponding
    physical occupancy functions and count of initialized slots. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Image
variable {s : Image} {f : Slots}

def write (s : Image) (count i : Nat) (w : Option UInt64) :=
  {s with count, cell := fun p => if i = p then w else s.cell p}
def take (s : Image) (i : Nat) := s.write (s.count-1) i none
def put (s : Image) (i : Nat) (w : UInt64) := s.write (s.count+1) i (some w)
def move (s : Image) (i j : Nat) := (s.write s.count i none).write s.count j (s.cell i)

@[simp] theorem cap_write (s : Image) (n i w) : (s.write n i w).cap = s.cap := rfl
@[simp] theorem count_write (s : Image) (n i w) : (s.write n i w).count = n := rfl
@[simp] theorem cell_write (s : Image) (n i w p) : (s.write n i w).cell p = if i = p then w else s.cell p := rfl

theorem write_cells (s : Image) (n i w) :
    (s.write n i w).cells = s.cells.set! i (w.map Value.word) := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro j hj hs
    have lt : j < s.cap := by simpa using hj
    rw [atIndex (s.write n i w) j lt,cell_write]
    simp only [Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds (show j < s.cells.size by simpa),atIndex s j lt]
    split <;> rfl

def Address (s : Slots) (a : Arg) (i : Nat) := ∃ w, readArg s a = .ok w ∧ w.toNat = i

theorem Address.ofWord {s : Slots} {i : Nat} (h : readArg s a = .ok i.toUInt64) (fit : i < 2^64) : Address s a i :=
  ⟨_,h,UInt64.toNat_ofNat_of_lt' fit⟩

theorem Holds.has (h : Holds f idx s) (arg : Address f a k) (lt : k < s.cap) :
    runOp policy f m (.shas idx a) = .ok ⟨(s.cell k).isSome,f,m⟩ := by
  obtain ⟨k,arg,rfl⟩ := arg
  simp only [runOp,h.indexed,arg,read s _ lt,bind,Except.bind,pure,Except.pure]
  cases s.cell k.toNat <;> rfl

theorem Holds.take (h : Holds f idx s) (arg : Address f a k) (lt : k < s.cap)
    (hit : s.cell k = some v) :
    runOp policy f m (.stake idx a j) =
      .ok ⟨true,(f.set! idx (some (s.take k).storage)).set! j (some (.word v)),m⟩ := by
  obtain ⟨k,arg,rfl⟩ := arg
  simp only [runOp,h.indexed,arg,read s _ lt,hit,Image.take,storage,write_cells,count_write,bind,Except.bind,pure,Except.pure]
  rfl

theorem Holds.put (h : Holds f idx s) (arg : Address f a k) (lt : k < s.cap)
    (empty : s.cell k = none) (item : liveAt f j = .ok (.word x)) :
    runOp policy f m (.sput idx a j) =
      .ok ⟨true,(f.set! j none).set! idx (some (s.put k x).storage),m⟩ := by
  obtain ⟨k,arg,rfl⟩ := arg
  simp only [runOp,h.indexed,arg,read s _ lt,empty,item,Image.put,storage,write_cells,count_write,bind,Except.bind,pure,Except.pure]
  rfl

theorem Holds.move (h : Holds f idx s) (src : Address f a k) (dst : Address f b j)
    (lt : k < s.cap) (le : j < s.cap) (live : s.cell k = some v) (empty : s.cell j = none) :
    runOp policy f m (.smove idx a idx b) = .ok ⟨true,f.set! idx (some (s.move k j).storage),m⟩ := by
  obtain ⟨k,src,rfl⟩ := src
  obtain ⟨j,dst,rfl⟩ := dst
  simp [runOp,h.indexed,src,dst,read s _ lt,read s _ le,live,empty,Image.move,storage,write_cells,bind,Except.bind,pure,Except.pure]

theorem Holds.move_empty (h : Holds f idx s) (src : Address f a k) (dst : Address f b j)
    (lt : k < s.cap) (empty : s.cell k = none) :
    runOp policy f m (.smove idx a idx b) = .ok ⟨false,f,m⟩ := by
  obtain ⟨k,src,rfl⟩ := src
  obtain ⟨j,dst,rfl⟩ := dst
  simp only [runOp,h.indexed,src,dst,read s _ lt,empty,bind,Except.bind,pure,Except.pure]; rfl
end Image

end Vive.Core.Reference.Library.WordDeque
