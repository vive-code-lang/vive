-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Domain
import ViveProofs.Renderer.Views.Region.Matrix.Domain
import Vive.Core.Native.ViewC.Region.Matrix.Binding
import ViveProofs.Arithmetic.Ambient.Region.Matrix.Execution

/-!
The shape guard covers every physical row load and store. Backing and descriptor equality survive the output writes, so the next row can read from the same allocation.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes valid)
open Native.ViewC.Region.Matrix (lane recipe)
open IEEE.Ambient (bits wordBits)
open Interleaving (Confined)

def input (args : Args) (views : Nat → ByteView) (m : Memory) (row : UInt64) : Reference.Ambient.Region.Input :=
  ⟨args.values,views,m,row⟩

structure Buffers (args : Args) (views : Nat → ByteView) (m : Memory) : Prop where
  heap : args.heap = m.regions
  source : Encodes (args.views 0) (views 0)
  dest : Encodes (args.views 1) (views 1)
  readable : Backed m (views 0)
  writable : Backed m (views 1)

variable {args : Args} {views : Nat → ByteView} {m : Memory} {k : Kernel} {i j : UInt64}
  (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)

theorem Buffers.next (b : Buffers args views m) (edit : Confined span m out) :
    Buffers {args with heap := out.regions} views out :=
  ⟨rfl,b.source,b.dest,b.readable.imp_right edit.valid,b.writable.imp_right edit.valid⟩

theorem word_bound (v : IEEE.Raw p) (big : Bool) : wordBits v ≤ (layout p big).maxValue := by
  have max_ : (layout p big).maxValue.toNat+1 = 2^p.width := by cases p <;> cases big <;> decide
  have lim := v.isLt
  rw [UInt64.le_iff_toNat_le,ViveProofs.Arithmetic.Ambient.wordBits_nat]
  omega

theorem size_pos (p : IEEE.Precision) : 0 < (bytes p).toUInt64.toNat := by cases p <;> decide

theorem samples (a : Args) (v : Nat → ByteView) (m : Memory) (i j : UInt64) :
    (recipe k).inner.samples (input a v m i) j.toNat =
      [(v 0).wordAt m ((i*a.values 3+j).toNat*bytes k.p) (layout k.p k.inputBig)] := by
  simp [recipe,Reference.Ambient.Region.Plan.samples,Reference.Ambient.Region.Lane.word,Reference.Ambient.Region.Lane.point,
    Reference.Ambient.Region.Grid.start,lane,field,input]

include ok in
theorem accepted : k.admits args ↔ Covers (sizes args) (bytes k.p).toUInt64.toNat (sizes args).rows.toNat := by
  rw [Kernel.admits,ok.1,admitted (size_pos k.p)]

include ok active mem

theorem source_span (row : i < args.values 2) (col : j < args.values 3) :
    (i*args.values 3+j).toNat * bytes k.p + bytes k.p ≤ (views 0).length := by
  have h := load_span (size_pos k.p) _ ((accepted ok).mp active) row col
  dsimp only [sizes] at h
  rw [h.1,←mem.source.length,←(size k.p).1]
  exact h.2.2

theorem writable (row : i < args.values 2) :
    (i*(bytes k.p).toUInt64).toNat = i.toNat*bytes k.p ∧ i.toNat*bytes k.p + bytes k.p ≤ (views 1).length := by
  have h := store_span (size_pos k.p) _ ((accepted ok).mp active) row
  simpa only [sizes,mem.dest.length,(size _).1] using h

theorem ready (row : UInt64) :
    Reference.Ambient.Region.Matrix.Ready (recipe k) (input args views m row) := by
  refine ⟨?_,?_,fun v => word_bound v k.outputBig⟩
  · intro m' i lt
    refine ⟨ok.2,?_⟩
    intro j _ lt' stream which
    obtain rfl := List.mem_singleton.mp which
    have room := source_span ok active mem lt lt'
    have lim := UInt64.toNat_lt (args.views 0).len
    rw [mem.source.length] at lim
    have bound := UInt64.toNat_lt (bytes k.p).toUInt64
    rw [(size _).1] at bound
    simp only [Reference.Ambient.Region.Lane.fits,Reference.Ambient.Region.Lane.point,Reference.Ambient.Region.Grid.start,
      Reference.Ambient.Region.Lane.word,recipe,lane,Option.elim,field,input,UInt64.ofNat_toNat]
    exact ⟨bound,by omega,room,representation _ _ _ _ _⟩
  · intro i lt
    have h := writable ok active mem lt
    simp only [recipe,input,field,h.1,(size _).1]
    exact ⟨h.2,mem.dest.external,h.1 ▸ UInt64.toNat_lt _⟩

theorem buffered (row : i < args.values 2) (col : j < args.values 3) :
    k.load.read k.p ⟨some big,true⟩ args (i*args.values 3+j) =
      some ((views 0).wordAt m ((i*args.values 3+j).toNat*bytes k.p) (layout k.p k.inputBig)) :=
  sampled mem.heap mem.source mem.readable (source_span ok active mem row col)

theorem wrote (row : i < args.values 2) (v : IEEE.Raw k.p) :
    let out := (recipe k).write (input args views m i) v
    k.store ⟨some big,true⟩ args i v = some out.regions ∧ Confined (Interleaving.covers (views 1)) m out := by
  have room := writable ok active mem row
  let n := i.toNat * bytes k.p
  let fmt := layout k.p k.outputBig
  have width_ : fmt.bytes = bytes k.p := field _ _
  have lim := UInt64.toNat_lt (args.views 1).len
  rw [mem.dest.length] at lim
  have bound : n < 2^64 := by omega
  have exact_ : n.toUInt64.toNat = n := Nat.mod_eq_of_lt bound
  have enough : n+fmt.bytes ≤ (views 1).length := by omega
  have fit : n.toUInt64.toNat + 0 + fmt.bytes ≤ (views 1).length := by simpa only [Nat.add_zero,exact_] using enough
  have writing := Packed.store mem.dest mem.writable fit ⟨some big,true⟩ (wordBits v)
  rw [exact_,Nat.add_zero] at writing
  have some_ : ((C.ByteIO.Host.mk (some big) true).select (some ⟨width k.p,k.outputBig⟩)).isSome := by
    cases k.p <;> cases k.outputBig <;> cases big <;> decide
  have pos := size_pos k.p
  rw [(size _).1] at pos
  have edit := Interleaving.field (word := wordBits v) (views 1) (mem.writable.nonempty (i := 0) (by omega)) enough
  have out_ : (recipe k).write (input args views m i) v = RepeatedStores.writeField (views 1) m n (wordBits v) fmt := by
    unfold Reference.Ambient.Region.Matrix.Map.write Reference.Ambient.Region.Matrix.Map.offset
    simp only [input,recipe,field,room.1]
    rfl
  rw [out_]
  refine ⟨?_,edit⟩
  unfold Kernel.store
  dsimp only [n] at bound
  simp [guard,bound,some_,mem.heap]
  simpa [n,fmt] using writing

end ViveProofs.Renderer.Views.Region.Matrix
