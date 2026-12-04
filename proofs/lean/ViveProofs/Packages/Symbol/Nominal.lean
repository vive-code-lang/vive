-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol.Identity

/-! Type arguments contribute their spelling and the identities of
    every nominal type nested in them, in declaration order. -/
namespace ViveProofs.Packages.Symbol
open Vive.Core Vive.Compiler.Package

def nominals : Ty → List String
  | .named n xs => n :: xs.flatMap (fun t => nominals t)
  | .array _ t | .view _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .slice t | .compact t | .ref t =>
    nominals t
  | _ => []
termination_by t => sizeOf t

def fields (r : Record) := [r.origin] ++
  (r.hostBinding.toList.flatMap fun h => [h.typeIdentity,h.dropSymbol,toString h.size,toString h.alignment]) ++
  (r.allocator.toList.flatMap fun a => [a.allocate, a.release])

def catalog (records : List Record) (n : String) := (records.find? (·.name == n)).toList.flatMap fields

private theorem flatMap {f g : α → List β} (xs : List α) (eq : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at eq
    simp only [List.flatMap_cons,eq.1,ih eq.2]

theorem descriptors (rs : List Record) (t : Ty) : nominalIdentities rs t = (nominals t).flatMap (catalog rs) := by
  fun_induction nominalIdentities rs t <;> simp only [nominalIdentities,nominals,List.flatMap_cons,List.flatMap_nil] <;> try assumption
  case case1 n ts ih =>
    have nested : ts.flatMap (fun t => nominalIdentities rs t) = (ts.flatMap (fun t => nominals t)).flatMap (catalog rs) := by
      rw [List.flatMap_assoc]
      exact flatMap ts ih
    rw [nested]
    unfold catalog
    cases rs.find? (·.name == n) <;> simp [fields]

theorem type_definition (rs : List Record) (t : Ty) :
    typeComponents rs t = typeLabel t :: (nominals t).flatMap (catalog rs) := by rw [typeComponents,descriptors]

theorem typed_token : label ∈ typeComponents rs t ↔ label = typeLabel t ∨
    ∃ n ∈ nominals t, ∃ rec, rs.find? (·.name == n) = some rec ∧ label ∈ fields rec := by
  simp [type_definition,catalog]

def Sources (i : ProcInstance) := i.types.flatMap nominals

theorem stable {providers : List String} {i : ProcInstance} {a b : List Record}
    (same : ∀ n ∈ Sources i, catalog a n = catalog b n) :
    workerSymbol a p i providers = workerSymbol b p i providers := by
  apply exact_iff.mpr
  refine ⟨rfl,rfl,?_⟩
  unfold components
  congr 1
  apply flatMap
  intro t hit
  simp only [type_definition,List.cons.injEq,true_and]
  exact flatMap _ (fun n m => same n (List.mem_flatMap.mpr ⟨t,hit,m⟩))

theorem incoming (p : CheckedProc) (n : String) (t : Ty) (providers : List String) (x y : List Record) :
    workerSymbol x p ⟨n,[t]⟩ providers = workerSymbol y p ⟨n,[t]⟩ providers ↔
      (nominals t).flatMap (catalog x) = (nominals t).flatMap (catalog y) := by
  simp [exact_iff,components,type_definition]

end ViveProofs.Packages.Symbol
