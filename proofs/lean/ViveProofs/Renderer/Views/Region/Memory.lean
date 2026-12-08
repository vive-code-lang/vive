-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Data
import Vive.C.Views.Runtime.Active
import Vive.C.Preprocessor.Arithmetic
import ViveProofs.Renderer.Views.Packed.Memory

/-!
# The active region reads the intended samples

When a recognized runtime header enables the region both of its
endian macros are present. Its typed-copy model consequently
supports either byte order. The byte offset of each indexed load
and all of its lanes fit the supplied backing, even for a view
whose first address is unaligned.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region
open C.Views.Runtime (Active Environment copies word)
open C.Preprocessor (Source)

private theorem present {env : Environment} {src : Source} {order : Bool}
    (exists_ : (src.macros.lookup (if order then "VV_BIG_WORD" else "VV_LITTLE_WORD")).isSome) :
    word env src order ≠ some .absent := by
  intro h
  unfold word at h
  split at h <;> try contradiction
  · rename_i empty
    rw [empty] at exists_
    contradiction
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    cases h

theorem both_orders (rt : Active env big header) (enabled : C.Preprocessor.Arithmetic.enabled rt.source.macros) :
    rt.host = ⟨some big,true⟩ := by
  simp only [C.Preprocessor.Arithmetic.enabled,Bool.and_eq_true] at enabled
  have fresh (order : Bool) : word env rt.source order ≠ some .absent := by
    apply present
    cases order
    · exact enabled.2
    · exact enabled.1.2
  have found := rt.parsed
  unfold copies at found
  split at found
  · rename_i _ h; exact (fresh _ h).elim
  · rename_i _ h; exact (fresh _ h).elim
  · exact Option.some.inj found.symm
  · contradiction

theorem size (p : IEEE.Precision) : (bytes p).toUInt64.toNat = bytes p ∧ 0 < (bytes p).toUInt64.toNat := by
  cases p <;> decide

theorem field (p : IEEE.Precision) (endian : Bool) : (layout p endian).bytes = bytes p := by
  cases p <;> cases endian <;> rfl

private theorem native (p : IEEE.Precision) (host big : Bool) (values : Nat → UInt8) :
    ((C.ByteIO.Host.mk (some host) true).select (some ⟨width p,big⟩)).map
      (fun c => c.load (C.ByteIO.sample (bytes p) values)) =
    some ((C.ByteIO.layout (layout p big)).read ⟨some host,true⟩ values) := by
  cases p <;> cases host <;> cases big <;> rfl

theorem sampled {i : UInt64} {args : Args} {m : Memory} {v : ByteView} {r : Load}
    (heap : args.heap = m.regions) (same : Encodes (args.views r.stream) v) (live : Backed m v)
    (fits : i.toNat * bytes p + bytes p ≤ v.length) :
    r.read p ⟨some host,true⟩ args i = some (v.wordAt m (i.toNat * bytes p) (layout p r.big)) := by
  let n := i.toNat * bytes p
  have lim := UInt64.toNat_lt (args.views r.stream).len
  rw [same.length] at lim
  have below : n < 2^64 := by omega
  have exact_ : n.toUInt64.toNat = n := Nat.mod_eq_of_lt below
  have room : n.toUInt64.toNat + 0 + (layout p r.big).bytes ≤ v.length := by rw [exact_,Nat.add_zero,field]; exact fits
  have pos := Packed.position same live room
  rw [exact_,Nat.add_zero] at pos
  let get := fun k => m.regions[v.region]![v.start+n+k]!
  have cvt := native p host r.big get
  have read := ByteIO.read_eq (layout p r.big) ⟨some host,true⟩ v m n
  change (C.ByteIO.layout (layout p r.big)).read ⟨some host,true⟩ get = _ at read
  rw [read] at cvt
  unfold Load.read
  rw [heap]
  cases hit : (C.ByteIO.Host.mk (some host) true).select (some ⟨width p,r.big⟩)
  · simp [hit] at cvt
  · dsimp only [n] at below pos
    simp [hit] at cvt
    simp at pos
    simp [hit,guard,below,pos]
    obtain ⟨_,_,_,rfl⟩ := same.stored
    exact cvt

end ViveProofs.Renderer.Views.Region
