-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Declarations.Catalog
import ViveProofs.Packages.Declarations.Producer

/-! Finiteness composes across packages. Give each supplier a level
    decreasing at cross-package parameter transfers. Then a cycle of
    transfers must be entirely local to one admitted publisher. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core
open Typing.Nominals (Admitted Path dependencies origin_iff)
open Records (Valid)
abbrev Images := List Image

def supplied (us : Images) := ordered Record.name (us.flatMap (·.records))

def owner (us : Images) (n : String) := us.findIdx fun u => (find Record.name u.records n).isSome

def scope (us : Images) (idx : Nat) := ((us[idx]?).map (·.records)).getD []

private theorem location (items : List α) (p : α → Bool) : items[items.findIdx p]? = items.find? p := by
  induction items with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.findIdx_cons,h,ih]

abbrev Files (us : Images) (rs : List Record) := Batch us (·.records) Record.name id rs

theorem Files.local_row (h : Files us rs) (mem : r ∈ rs) :
    findDecl? (scope us (owner us r.name)) Record.name r.name = some r := by
  obtain ⟨u,source,row⟩ := h.selected.mp mem
  have at_ : us[owner us r.name]? = some u := (location ..).trans source
  simp only [scope,at_,Option.map_some,Option.getD_some]
  simpa only [findDecl?,List.findM?_id,find] using row

theorem Files.local_edge (h : Files us rs) (e : TypeGrowth.Edge) (used : e ∈ dependencies rs)
    (same : owner us e.dst.1 = owner us e.src.1) : e ∈ dependencies (scope us (owner us e.src.1)) := by
  cases origin_iff.mp used with
  | @field n args key t x r f hr hf loc slot var =>
    have start := (findDecl?_member (h.local_row hr)).1
    cases seen : findDecl? rs Record.name n
    · simp [seen] at slot
    obtain ⟨dst,name⟩ := findDecl?_member seen
    have row := h.local_row dst
    change owner us n = owner us r.name at same
    rw [name,same] at row
    exact origin_iff.mpr (.field start hf loc (by simpa [seen,row] using slot) var)

def Owned (us : Images) := ∀ u ∈ us, Admitted u.records

theorem Owned.at_ (ok : Owned us) (i : Nat) : Admitted (scope us i) := by
  cases hit : us[i]?
  · simp [scope,hit,Admitted,show dependencies [] = [] by rfl]
  · rename_i u
    simpa [scope,hit] using ok u (List.mem_of_getElem? hit)

def OrderedBy (us : Images) (level : Nat → Nat) (rs : List Record) :=
  ∀ e ∈ dependencies rs, owner us e.dst.1 = owner us e.src.1 ∨ level (owner us e.dst.1) < level (owner us e.src.1)

def Layered (us : Images) := ∃ level, OrderedBy us level (supplied us)

private theorem stays (h : Files us rs) (order : OrderedBy us level rs) (visited : Path (dependencies rs) a b) :
    (owner us b.1 = owner us a.1 ∧ Path (dependencies (scope us (owner us a.1))) a b) ∨
      level (owner us b.1) < level (owner us a.1) := by
  induction visited with
  | refl => exact .inl ⟨rfl,.refl⟩
  | link used _ ih =>
    rcases order _ used with here | beyond
    · rw [here] at ih
      rcases ih with ⟨same,p⟩|later
      · exact .inl ⟨same,.link (h.local_edge _ used here) p⟩
      · exact .inr later
    · rcases ih with ⟨same,_⟩|later
      · exact .inr (same.symm ▸ beyond)
      · exact .inr (Nat.lt_trans later beyond)

theorem Files.valid (h : Files us rs) (owned : Owned us) (layers : Layered us) : Valid rs := by
  obtain ⟨level,order⟩ := layers
  have eq : rs = supplied us := h.order
  rw [←eq] at order
  refine ⟨?_,h.distinct⟩
  intro edge used grows back
  rcases stays h order back with ⟨same,internal⟩ | beyond
  · rw [←same] at internal
    exact owned.at_ _ edge (h.local_edge _ used same.symm) grows internal
  · rcases order _ used with same | prior
    · rw [same] at beyond; exact Nat.lt_irrefl _ beyond
    · exact Nat.lt_irrefl _ (Nat.lt_trans prior beyond)

theorem typed (ran : Vive.Compiler.Package.link us = .ok g) (owned : Owned us) (order : Layered us) :
    Valid g.records := Files.valid (linked ran) owned order

/-- An ordering over all nominal field references is sufficient. Only
    parameter transfers actually need to respect package levels. -/
def OrderedFields (us : Images) (level : Nat → Nat) :=
  ∀ i, ∀ r ∈ scope us i, ∀ f ∈ r.fields, ∀ n ∈ Check.recordDeps f.ty,
    owner us n = i ∨ level (owner us n) < level i

theorem Files.layered (h : Files us rs) (order : OrderedFields us level) : Layered us := by
  refine ⟨level,?_⟩
  have eq : rs = supplied us := h.order
  rw [←eq]
  intro e link_
  cases origin_iff.mp link_ with
  | @field _ _ _ _ _ _ _ hr hf site _ _ =>
    exact order _ _ (findDecl?_member (h.local_row hr)).1 _ hf _ (Check.NominalGrowth.named site)

theorem Owned.admit (earlier : Owned us)
    (ok : Vive.Compiler.Package.admit identity modules deps previous origins hidden symbols = .ok result) :
    Owned (result.image :: us) := by
  intro item hit
  rcases List.mem_cons.mp hit with rfl|h
  · exact (admitted ok).growth
  · exact earlier _ h

theorem Owned.refresh (earlier : Owned us) (mem : img ∈ us)
    (ok : Vive.Compiler.Package.refresh img deps = .ok new) : Owned (new :: us) := by
  obtain ⟨_,_,done⟩ := Publication.refreshed ok
  have same := congrArg Vive.Compiler.Package.Unit.records done.metadata
  change new.records = img.records at same
  intro item hit
  rcases List.mem_cons.mp hit with rfl|h
  · rw [same]; exact earlier _ mem
  · exact earlier _ h

end ViveProofs.Packages.Declarations
