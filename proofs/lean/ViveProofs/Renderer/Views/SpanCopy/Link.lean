-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Backing
import ViveProofs.Renderer.Views.Relocate.Link

/-! Link the actual pointer arguments and the ordered helper
    from the C header to both array descriptors. The flat memory
    relation retains the effect of every overlapping store. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy

open Renderer.Copying.Allocations (Walk Mirror Placement)
open C.Copying.Ordered (Arguments Region)
variable {bases : Bases} {j : Job} {m out : Heap} {ptr : Bool → Location}

abbrev physical (j : Job) (bases : Bases) (d : Bool) :=
  (j.side d).data.address bases + (j.side d).pos j.first

def arguments (j : Job) (bases : Bases) (n : Nat) : Arguments := ⟨physical j bases false,physical j bases true,n.toUInt64,1,false⟩

private abbrev origin := Renderer.Copying.Allocations.address

private def startAt (j : Job) (ptr : Bool → Location) (bases : Bases) (d) :=
  origin bases (ptr d) + (j.side d).offset.toNat + j.first.toNat

def region (j : Job) (ptr : Bool → Location) (bases : Bases) (n : Nat) : C.Copying.Ordered.Region :=
  ⟨n,startAt j ptr bases false,startAt j ptr bases true,false⟩

private theorem pointer (place : Placement bases m) (cover : Covers j ptr m)
    (fits : Room j n) (le : k ≤ n) (pos : 0 < k) (d : Bool) :
    (physical j bases d).toNat = startAt j ptr bases d ∧
      Core.ByteRanges.valid ⟨physical j bases d,k.toUInt64,mode⟩ := by
  let s := j.side d
  let x := s.pos j.first
  have eq : x.toNat = s.offset.toNat+j.first.toNat := by simpa using fits.addr (k:=0) (by omega) d
  have bound : x.toNat+k ≤ s.data.len.toNat := by
    rw [eq]
    exact Nat.le_trans (Nat.add_le_add_left le _) (fits.areas d)
  have n_ : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2^64 by have := s.data.len.toNat_lt; omega)
  let v := C.Views.Relocate.Job.mk s.data x x k.toUInt64 false
  have room : v.fits x := by simpa [v,C.Views.Relocate.Job.fits,n_]
  obtain ⟨where_,safe⟩ := Relocate.valid (j:=v) place (cover d) ⟨room,room⟩ (show k ≤ k.toUInt64.toNat by omega) pos
  constructor
  · have val := congrArg C.Copying.Ordered.Region.src where_
    change (s.data.address bases + x.toNat.toUInt64).toNat = origin bases (ptr d)+x.toNat at val
    rw [show x.toNat.toUInt64 = x from UInt64.ofNat_toNat,eq] at val
    simpa only [physical,startAt,Nat.add_assoc] using val
  · have val := safe.read
    change Core.ByteRanges.valid ⟨s.data.address bases+x.toNat.toUInt64,k.toUInt64,_⟩ at val
    rw [show x.toNat.toUInt64 = x from UInt64.ofNat_toNat] at val
    exact val

theorem positions (place : Placement bases m) (cover : Covers j ptr m)
    (fits : Room j n) (le : k ≤ n) (pos : 0 < k) :
    (arguments j bases k).region = region j ptr bases k ∧ Renderer.Copying.Ordered.Fits (arguments j bases k) k := by
  have n_ : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2^64 by have := j.limit.toNat_lt; have := fits.stop; omega)
  obtain ⟨s,read⟩ := pointer place cover fits le pos false
  obtain ⟨t,write⟩ := pointer place cover fits le pos true
  constructor
  · simp only [arguments,Arguments.region,region,s,t,n_]
  · exact ⟨read,write,by change 0<1;decide,by change 1≤8;decide,by simpa [arguments] using n_.symm⟩

theorem walk (ptrs : ∀ d, (j.side d).data.data = some (ptr d)) (fit : Room j n)
    (h : j.history m r = some out) (le : r ≤ k) (stop : k ≤ n) : Walk bases (region j ptr bases k) 0 r m out := by
  let range := region j ptr bases k
  induction r generalizing out with
  | zero => cases Option.some.inj h; exact .stop
  | succ i ih =>
    obtain ⟨mid,got,one⟩ := Option.bind_eq_some.mp h
    obtain ⟨b,read,write⟩ := Option.bind_eq_some.mp one
    let at_ := fun d => ((j.side d).pos (j.index i)).toNat
    have points d : (j.side d).data.at? ((j.side d).pos (j.index i)) = some ((ptr d).plus (at_ d)) := by
      simp [Descriptor.at?,ptrs,at_]
    have site d : origin bases ((ptr d).plus (at_ d)) = range.part (startAt j ptr bases d) i 1 := by
      unfold origin
      rw [Renderer.Copying.Allocations.address_plus]
      unfold at_
      rw [fit.addr (by omega)]
      change _ = startAt j ptr bases d+i
      unfold startAt origin
      omega
    have visit_ : Renderer.Copying.Allocations.Visit bases range i mid out :=
      .descriptors (points false) (points true) (site false) (site true) read write
    exact (ih got (by omega)).append (by simpa only [Nat.zero_add] using visit_)

theorem linked (code : C.Copying.Ordered.Checked clang header) (fit : Room j n) (cover : Covers j ptr m)
    (initial : Mirror bases m flat) (pos : 0 < k) (le : k ≤ n) :
    ∃ out updated, j.history m k = some out ∧ C.Copying.Ordered.invoke header clang helpers (arguments j bases k) flat = some updated ∧
      Mirror bases out updated := by
  obtain ⟨out,samples,_⟩ := cover.reached fit le
  obtain ⟨region_,pass⟩ := positions initial.toPlacement cover fit le pos
  have line := walk (bases:=bases) (fun d => (cover d).ptr) fit samples (Nat.le_refl _) le
  rw [←region_] at line
  obtain ⟨next,packed,seen⟩ := line.ordered initial code pass rfl
  exact ⟨out,next,samples,packed,seen⟩

end ViveProofs.Renderer.Views.SpanCopy
