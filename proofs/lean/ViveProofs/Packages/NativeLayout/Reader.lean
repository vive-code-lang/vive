-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.NativeLayout.Link
import ViveProofs.Packages.Codec.Memo.Command

/-! Inspect a link using the record inventories checked by its source
    packages. A context contributes records when all of its schemas
    survive the link. Each selected record needs one such context. -/
namespace ViveProofs.Packages.NativeLayout
open Vive.Core
open Cost.Cache (Job Request)
open Cost.Inline (Schema schema Includes)
open Declarations (Images)
open Vive.Compiler.Package (link)

structure Inventory where
  records : List Record
  source : Declared records

def Inventory.job (j : Job) (read : Request.prepare r = .ok j) : Inventory := ⟨j.bound.records,prepared read⟩

def Inventory.read (r : Request) : Result Inventory :=
  match h : r.prepare with
  | .error e => .error e
  | .ok j => .ok (job j h)

private def inside (xs target : List Schema) := xs.all fun d => decide (d ∈ target)

private theorem inside_iff : inside xs target ↔ xs ⊆ target := by
  simp only [inside,List.all_eq_true,decide_eq_true_eq]
  rfl

def Inventory.schemas (s : Inventory) := s.records.map schema

private def check (inputs : List Inventory) (target : List Record) :=
  let rows := target.map schema
  inside rows ((inputs.map Inventory.schemas).filter (inside · rows)).flatten

def Supported (inputs : List Inventory) (target : List Record) :=
  ∀ s ∈ target.map schema, ∃ src ∈ inputs, s ∈ src.schemas ∧ Includes src.records target

private theorem listed : check inputs target ↔ Supported inputs target := by
  simp only [check,inside_iff]
  constructor
  · intro h s mem
    obtain ⟨xs,m,own⟩ := List.mem_flatten.mp (h mem)
    obtain ⟨used,all⟩ := List.mem_filter.mp m
    obtain ⟨source,hit,rfl⟩ := List.mem_map.mp used
    exact ⟨source,hit,own,inside_iff.mp all⟩
  intro h s mem
  obtain ⟨src,m,own,all⟩ := h s mem
  exact List.mem_flatten.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem m,inside_iff.mpr all⟩,own⟩

theorem Supported.covered (ok : Supported inputs target) : Covered target := by
  intro r m
  obtain ⟨src,_,hit,all⟩ := ok (schema r) (List.mem_map_of_mem m)
  obtain ⟨d,seen,same⟩ := List.mem_map.mp hit
  exact ⟨src.records,d,src.source,seen,same,all⟩

structure Certificate (us : Images) where
  graph : Checked
  source : link us = .ok graph
  catalogs : Catalogs us

private theorem certificate_ (h : link us = .ok g) (ok : check inputs g.records) : Catalogs us := by
  have c := (listed.mp ok).covered
  rw [(Declarations.linked h).order] at c
  exact c

def certify (inputs : List Inventory) (us : Images) : Result (Certificate us) :=
  match h : link us with
  | .error e => .error e
  | .ok p =>
    if c : check inputs p.records then .ok ⟨p,h,certificate_ h c⟩
    else .error "missing a compatible source catalog for a linked record"

theorem certify_iff (inputs : List Inventory) (us : Images) :
    (certify inputs us).isOk ↔ ∃ p, link us = .ok p ∧ Supported inputs p.records := by
  unfold certify
  split
  · rename_i error ran; simp [ran,Except.isOk,Except.toBool]
  · rename_i p ran
    by_cases valid : check inputs p.records <;> simp [ran,valid,←listed,Except.isOk,Except.toBool]

theorem Certificate.profile (c : Certificate us) : Cost.NativeLayout.Profile c.graph.records := linked c.catalogs c.source
/-- The current admission's own catalog includes its suppliers' record
    declarations. Capture it directly from the request and loaded image. -/
def inspect (req : Vive.Compiler.Package.SourceRequest) (deps : Images) (out : Vive.Compiler.Package.Admitted) :
    Result (Certificate (out.product.image :: deps)) := do
  let source ← Inventory.read (Codec.Memo.job req deps out)
  certify [source] (out.product.image :: deps)

theorem Inventory.read_eq (done : Request.prepare r = .ok j) : read r = .ok (job j done) := by
  unfold read
  split
  · rename_i e bad; rw [bad] at done; contradiction
  · rename_i x seen; cases Except.ok.inj (seen.symm.trans done); rfl

theorem inspection (ran : (Codec.Memo.job req deps out).prepare = .ok j)
    (linked_ : link (out.product.image :: deps) = .ok p) :
    (inspect req deps out).isOk ↔ Supported [Inventory.job j ran] p.records := by
  unfold inspect
  rw [Inventory.read_eq ran]
  simp only [bind,Except.bind,certify_iff,linked_,Except.ok.injEq,exists_eq_left']

end ViveProofs.Packages.NativeLayout
