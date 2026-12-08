-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Core.Reference.ByteRegion

namespace ViveProofs.Scheduling.Lexical.Host.Relocation
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical

def pointer (f : Nat → Nat) (b : ByteView) :=
  {b with region := match b.region with
    | .stored i => .stored (f i)
    | .immutable bytes => .immutable bytes}

@[simp] theorem external : (pointer f b).external = b.external := by
  obtain ⟨r,_,_⟩ := b
  cases r <;> rfl

def descriptor (f : Nat → Nat) : Borrow → Borrow
  | .words xs => .words xs
  | .bytes b => .bytes (pointer f b)

@[simp] theorem medium : (descriptor f b).medium = b.medium := by cases b <;> rfl

@[simp] theorem slice : (descriptor f b).slice i n = (b.slice i n).map (descriptor f) := by
  cases b with
  | words xs => cases h : Span.project xs i n <;> simp [descriptor,Borrow.slice,h]
  | bytes b => simp [descriptor,Borrow.slice,ByteView.window,pointer]; split <;> rfl

@[simp] theorem between : (descriptor f b).between lo hi = (b.between lo hi).map (descriptor f) := by
  unfold Borrow.between; split <;> simp

/-- A renumbering preserves region reads and updates. The rest of
    the proof transports lexical computations through such a map. -/
structure Map where
  index : Nat → Nat
  mem : Memory → Memory
  read : ∀ m r, (mem m).regions[index r]! = m.regions[r]!
  set : ∀ m r b, {mem m with regions := (mem m).regions.set! (index r) b} = mem {m with regions := m.regions.set! r b}

/-- Insert the compiler's literal pool before all external regions. -/
def prepend (pool : Array ByteArray) : Map where
  index := (pool.size+·)
  mem := fun m => {m with regions := pool ++ m.regions}
  read := by
    intro m r
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append_right,Nat.add_sub_cancel_left]
  set := by
    intro m r b
    simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds_append_right,Nat.add_sub_cancel_left]

variable (x : Map)

private theorem packed : readPacked (pointer x.index b) (x.mem m) i fmt = readPacked b m i fmt := by
  obtain ⟨r,_,_⟩ := b
  cases r <;> simp [readPacked,pointer,FieldSlice.regionOctets,x.read]

private theorem put : putByte (pointer x.index b) (x.mem m) i w = x.mem (putByte b m i w) := by
  obtain ⟨r,_,_⟩ := b
  cases r with
  | immutable _ => rfl
  | stored _ =>
    simp only [putByte,pointer,ByteRegion.set,ByteRegion.get_stored,x.read]
    exact x.set ..

private theorem write : writeByte (pointer x.index b) (x.mem m) i w = (writeByte b m i w).map id x.mem := by
  have len : (pointer x.index b).length = b.length := rfl
  unfold writeByte
  rw [len,external]
  split <;> simp [Prod.map,put]

theorem apply (op : Access) (b : Borrow) (m : Memory) (args : Packet) :
    op.apply (descriptor x.index b) (x.mem m) args = (op.apply b m args).map id x.mem := by
  induction op generalizing b args with
  | within op ih =>
    rcases args with _|⟨lo,_|⟨hi,args⟩⟩ <;> try rfl
    cases h : b.between lo hi <;> simp [Access.apply,h,ih,Prod.map]
  | _ =>
    cases b <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
    all_goals simp only [descriptor,Access.apply,packed,write,Prod.map,id_eq]

end ViveProofs.Scheduling.Lexical.Host.Relocation
