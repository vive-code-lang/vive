-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Extent
import ViveProofs.Surface.Layout.Representation.Positive

/-! Generated contracts refer to positions within the physical
    carrier. Their enclosing tags form a strictly increasing
    sequence ending before the constrained word. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

open Representation (CompleteSource)
open ViveProofs.Packages.Refinements (Representable)

structure Earlier (gs : Guards) (off : Nat) : Prop where
  ordered : gs.Pairwise (fun a b => a.1 < b.1)
  prior : ∀ g ∈ gs, g.1 < off

theorem Earlier.raise (before : Earlier gs i) (move : i ≤ j) : Earlier gs j :=
  ⟨before.ordered,fun g mem => Nat.lt_of_lt_of_le (before.prior g mem) move⟩

theorem Earlier.enter (before : Earlier gs i) (advance : i < j) (a) : Earlier (selected gs i a) j := by
  constructor
  · apply List.pairwise_append.mpr
    exact ⟨before.ordered,by simp,by simpa using before.prior⟩
  · exact List.forall_mem_append.mpr ⟨(before.raise (Nat.le_of_lt advance)).prior, by simpa using advance⟩

structure Located (edge : String) (at_ size : Nat) (row : WordContract) : Prop where
  exit_ : row.«when» = edge
  begin_ : at_ ≤ row.slot
  end_ : row.slot < at_ + size
  interval : Representable row
  guards : Earlier row.guards row.slot

theorem Located.enclose (h : Located edge (i+j) n r) (fits : j+n ≤ size) : Located edge i size r := by
  obtain ⟨exit_,lo,hi,rep,order⟩ := h
  exact ⟨exit_,by omega,by omega,rep,order⟩

private theorem restricted (on : Earlier gs off) (live : 0 < size) (hit : r ∈ restrict edge off gs lo hi) :
    Located edge off size r := by
  unfold restrict at hit
  split at hit
  · cases hit
  rw [List.mem_singleton.mp hit]
  refine ⟨rfl,Nat.le_refl _,?_,?_,on⟩
  · change off < off+size
    omega
  · change (lo % (2^64)).toNat < 2^64 ∧ (hi % (2^64)).toNat < 2^64
    omega

private theorem padded (on : Earlier gs off)
    (hit : r ∈ fill edge off (selected gs off a) size width) :
    Located edge off (1+width) r := by
  obtain ⟨lane,m,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,bound⟩ := lane_iff.mp m
  refine ⟨rfl,?_,?_,by constructor <;> exact Nat.zero_lt_succ _,?_⟩
  · change off ≤ off+1+lane
    omega
  · change off+1+lane < off+(1+width)
    omega
  · exact on.enter (j := off+1+lane) (by omega) a

theorem size_bounds (c : CompleteSource e) (edge : String) (t : Ty) (on : Earlier gs off)
    (mem : r ∈ emitted e edge t off gs) : Located edge off (e.width t) r := by
  induction t using c.certified.nesting.induction generalizing off gs with
  | h t ih =>
    rw [generated c.certified edge, describe] at mem
    cases shape : form e t <;> rw [shape] at mem
    next => cases mem
    next lo hi => exact restricted on (c.positive t) mem
    next fs =>
      obtain ⟨f,here,child⟩ := List.mem_flatMap.mp mem
      have loc := Array.mem_toList.mp here
      have step := ih f.type (field_at shape loc) (on.raise (Nat.le_add_right ..)) child
      exact step.enclose (product_fit c.certified shape loc)
    next arms_ =>
      rcases List.mem_append.mp mem with tag|rows
      · exact restricted on (c.positive t) tag
      obtain ⟨a,m,body⟩ := List.mem_flatMap.mp rows
      have arm := Array.mem_toList.mp m
      rcases List.mem_append.mp body with active|pad
      · obtain ⟨f,here,child⟩ := List.mem_flatMap.mp active
        have loc := Array.mem_toList.mp here
        obtain ⟨start,width⟩ := arm_field_fit c.certified shape arm loc
        have guard := on.enter (j := off+f.offset) (by omega) a
        exact (ih f.type (field_in shape arm loc) guard child).enclose width
      obtain ⟨_,_,tag,indices⟩ := tagged_form shape
      have width := Positions.tagged_width c.certified tag
      rw [←indices] at width
      rw [width]
      exact padded on pad

/-- Every generated word check lies inside the carrier vector. Its
    enclosing tags occur in order strictly before the checked word. -/
theorem carrier_bounds (c : CompleteSource e) (mem : r ∈ ranges e t off edge) :
    Located edge off (carrierCount e t) r := by
  have raw : r ∈ emitted e edge t off [] := Array.mem_toList.mpr mem
  unfold carrierCount
  split
  · rename_i packed
    rw [generated c.certified edge,describe,form,if_pos packed] at raw
    cases raw
  · exact size_bounds c edge t ⟨by simp,by simp⟩ raw

end ViveProofs.Surface.Layout.Contracts
