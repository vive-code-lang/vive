-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import ViveProofs.Packages.Declarations.Union
import ViveProofs.Compiler.ByteLiterals.Intern

namespace ViveProofs.Packages.Declarations
open Vive.Core Vive.Compiler.Package
open AdmissionInstances (fixedChoice)
abbrev Image := Vive.Compiler.Package.Unit
variable {α : Type} {key : α → String}

def supplier (rows : Image → List α) (key : α → String) (units : List Image) (name : String) :=
  units.find? fun u => (find key (rows u) name).isSome

private theorem flatten : find key (us.flatMap rows) n =
    (supplier rows key us n).bind (fun u => find key (rows u) n) := by
  unfold supplier
  induction us with
  | nil => rfl
  | cons u us ih =>
    have read : find key ((u::us).flatMap rows) n = (find key (rows u) n).or (find key (us.flatMap rows) n) :=
      List.find?_append
    rw [read,ih,List.find?_cons]
    cases h : find key (rows u) n <;> simp [h]

variable {β : Type} [BEq β] {value : α → β}

theorem Consistent.comparison (h : Consistent key value prior (pre++x::rest))
    (before : find key (prior++pre) (key x) = some y) : value y == value x := by
  induction pre generalizing prior with
  | nil => exact h.1 y (by simpa using before)
  | cons a as ih => exact ih h.2 (by simpa using before)

structure Batch (units : List Image) (rows : Image → List α) (key : α → String) (value : α → β)
    (out : List α) : Prop where
  compatible : Consistent key value [] (units.flatMap rows)
  order : out = ordered key (units.flatMap rows)

theorem batch (ok : unionBy (units.flatMap rows) key value = .ok out) : Batch units rows key value out :=
  ⟨(merged.mp ok).1,(merged.mp ok).2⟩

theorem Batch.distinct (s : Batch units rows key value out) : (out.map key).Nodup := by
  rw [s.order]
  exact Declarations.distinct

theorem Batch.selected (s : Batch units rows key value out) :
    x ∈ out ↔ ∃ u, supplier rows key units (key x) = some u ∧ find key (rows u) (key x) = some x := by
  rw [s.order,included,flatten]
  cases supplier rows key units (key x) <;> simp

theorem Batch.source (s : Batch units rows key value out) (use_ : x ∈ out) :
    ∃ u ∈ units, supplier rows key units (key x) = some u ∧ x ∈ rows u := by
  obtain ⟨u,src,row⟩ := s.selected.mp use_
  exact ⟨u,List.mem_of_find?_eq_some src,src,List.mem_of_find?_eq_some row⟩

theorem Batch.saved [LawfulBEq β] (s : Batch units rows key value out) (u : Image) (owner : u ∈ units) (has_ : x ∈ rows u) :
    ∃ y, find key out (key x) = some y ∧ value y = value x := by
  rw [s.order,lookup]
  have m : x ∈ units.flatMap rows := List.mem_flatMap.mpr ⟨u,owner,has_⟩
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem m
  have valid := s.compatible
  rw [eq] at valid ⊢
  have read : find key (pre++x::rest) (key x) = (find key pre (key x)).or (some x) := by
    simp [find]
  rw [read]
  cases prior : find key pre (key x)
  · exact ⟨x,rfl,rfl⟩
  · exact ⟨_,rfl,eq_of_beq (valid.comparison prior)⟩

/-- The selected invocation before following any worker specialization. -/
def application (methods : MethodTable) (call : ProcInstance) :=
  (methods.step call ProcedureBindings.receiverTarget?).resolve call

private theorem selected_choices {methods : MethodTable} (enabled : ¬methods.isEmpty)
    (ok : checkChoices methods choices = .ok ()) :
    ∀ c ∈ choices, fixedChoice methods.direct.lookup c.1 false ∧ application methods c.1 = .ok (c.2.getD c.1) := by
  unfold checkChoices at ok
  rw [if_neg enabled] at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,loop,_⟩ := Result.bind_ok ok
  refine Result.each loop ?_
  rintro ⟨call,target⟩ prev ack done
  obtain ⟨selected,run,accept⟩ := Result.bind_ok done
  dsimp only at accept
  split at accept
  next same =>
    cases accept
    simp only [Bool.and_eq_true] at same
    rw [eq_of_beq same.1] at run
    exact ⟨⟨_,rfl⟩,same.2,run⟩
  next => cases accept

structure Catalog (units : List Image) (out : Image) : Prop where
  headers : Batch units (·.headers) (fun h => h.file.getD "") (Normalized.header ∘ headerContract) out.headers
  records : Batch units (·.records) Record.name id out.records
  slices : Batch units (·.slices) (fun s => s.source.name) Normalized.slice out.slices
  residents : Batch units (·.residents) Prod.fst id out.residents
  methods : mergeMethods units = .ok out.methods
  /-- A nonempty merged policy preserves each recorded fixed choice. -/
  applications : ¬out.methods.isEmpty → ∀ u ∈ units, ∀ c ∈ u.choices?.getD [],
    fixedChoice out.methods.direct.lookup c.1 false ∧ application out.methods c.1 = .ok (c.2.getD c.1)

theorem coalesced (ok : coalesce units = .ok out) : Catalog units out := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,headers,ok⟩ := Result.bind_ok ok
  obtain ⟨_,records,ok⟩ := Result.bind_ok ok
  obtain ⟨_,slices,ok⟩ := Result.bind_ok ok
  obtain ⟨_,residents,ok⟩ := Result.bind_ok ok
  obtain ⟨_,methods,finish⟩ := Result.bind_ok ok
  cases finish
  obtain ⟨_,merged,step⟩ := Result.bind_ok methods
  obtain ⟨_,choices,finish⟩ := Result.bind_ok step
  cases finish
  refine ⟨batch headers,batch records,batch slices,batch residents,merged,?_⟩
  intro enabled unit inside choice recorded
  exact selected_choices enabled choices choice (List.mem_flatMap.mpr ⟨unit,inside,recorded⟩)

theorem linked (ok : link units = .ok g) : Batch units (·.records) Record.name id g.records := by
  obtain ⟨combined,join,more⟩ := Result.bind_ok ok
  obtain ⟨lib,_,finish⟩ := Result.bind_ok more
  cases finish
  rw [Compiler.ByteLiterals.intern_eq]
  exact (coalesced join).records

end ViveProofs.Packages.Declarations
