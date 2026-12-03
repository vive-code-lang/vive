-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Owners.Statements
import ViveProofs.ABI.Mapped.Owners.Runtime.Acquire

/-! When the parsed overwrite allocator succeeds, its fresh block starts
    with unspecified words. The parsed stores initialize the offsets that
    need defaults. Every remaining unspecified word has a first-use proof. -/
namespace ViveProofs.Renderer.Owners
open Vive.C.Owners.Allocation
open Vive.C.Mapped.Owners (Data)
open Vive.C.Mapped.Owners.Runtime (Checked)
open Vive.Compiler.Optimization.OwnerDefaults
open Vive.Core.Reference

def materialize (data : Data) (values : Contents) := data.mapIdx (fun i cell => cell.getD (values i))

theorem fill (xs : List Store) (data : Data) (i : Nat) :
    (xs.foldl clearWords data)[i]? =
      data[i]?.map (fun v => if Covered (xs.map Store.range) i then some 0 else v) := by
  induction xs generalizing data with
  | nil => simp [Covered]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons]
    have eq : Covered (x.range :: xs.map Store.range) i ↔ Includes x.range i ∨ Covered (xs.map Store.range) i := by
      simp [Covered]
    by_cases one : Includes x.range i <;> by_cases more : Covered (xs.map Store.range) i <;>
      simp [eq,one,more,clearWords,Function.comp_def,show x.includes i = Includes x.range i from rfl]

structure Prepared (words : Nat) (rs : Vive.Core.Initialization.ZeroRanges) (bytes : Data) : Prop where
  fits : WellSized (2^64-1) words
  cell : ∀ i, bytes[i]? = if i < words then some (if Covered rs i then some 0 else none) else none

theorem acquired (hdr : Checked observe header) (block : Block)
    (granted : hdr.library.link.new alloc book .overwrite n = some (some buf,after_)) :
    Prepared n.toNat (block.stores.map Store.range) (block.cleared buf.data) := by
  obtain ⟨permits,rfl⟩ := (ABI.Mapped.Owners.Header.acquired_iff hdr alloc book .overwrite n buf).mp ⟨after_,granted⟩
  constructor
  · have bound := permits.1
    unfold Vive.C.Mapped.Owners.limit at bound
    unfold WellSized
    omega
  · intro i
    unfold Block.cleared
    rw [fill]
    by_cases inside : i < n.toNat <;> simp [Vive.C.Mapped.Owners.fresh,inside]

theorem Parsed.acquired {r : Request} {b : Block} (parsed : Parsed e r rs stmt b) (hdr : Checked observe header)
    (granted : hdr.library.link.new alloc book .overwrite r.words = some (some buf,after_)) :
    Prepared r.words.toNat rs (b.cleared buf.data) := by
  rw [←parsed.2.1.2.2.2.2]
  exact Owners.acquired hdr b granted

theorem Prepared.live (p : Prepared n rs bytes) (h : review g site n rs = .ok regions)
    (unknown : bytes[i]? = some none) : Safe g n i site := by
  rw [p.cell] at unknown
  split at unknown <;> try contradiction
  split at unknown <;> try contradiction
  exact (reviewed h).2 _ (by assumption) (by assumption)

theorem Prepared.contents (p : Prepared n rs bytes) (values : Contents) :
    materialize bytes values = zeroRanges (seed n values) rs := by
  apply Array.ext_getElem?
  intro i
  simp only [materialize,Array.getElem?_mapIdx,p.cell,zeroRanges_get,seed]
  by_cases inside : i < n <;> by_cases zero : Covered rs i <;> simp [inside,zero]

/-- Enter the successful allocation's continuation with the partial
    contents produced by the native block. All possible resolutions
    of its indeterminate cells give the ordinary machine result. -/
theorem Prepared.continue_ (p : Prepared n rs data) (safe : review g ⟨name,y,dst,[]⟩ n rs = .ok regions)
    (resolved : g.findProc? name = some q) (slots : Slots) (ident : Nat) (values : Contents) :
    Machine.exec g policy fuel ⟨q,y,slots.set! dst (some (.owner ident (materialize data values)))⟩ ks m =
      Machine.exec g policy fuel ⟨q,y,slots.set! dst (some (.owner ident (Array.replicate n 0)))⟩ ks m := by
  let d := fresh (seed n values) rs
  have start : d.SafeAt g ⟨name,y,dst,[]⟩ := fresh_safe (by simpa using safe)
  have before : d.before = Array.replicate n 0 := by simp [d,fresh]
  have after_ : d.after = materialize data values := (p.contents values).symm
  rw [←after_,←before,←Patch.install]
  exact (Aligned.exec (.here resolved .root (.patch start)) fuel).symm

end ViveProofs.Renderer.Owners
