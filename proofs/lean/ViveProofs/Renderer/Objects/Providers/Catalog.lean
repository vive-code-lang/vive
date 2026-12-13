-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import ViveProofs.Renderer.Objects.Providers
import ViveProofs.Renderer.Objects.Names.Callable
import Vive.Core.Native.ProviderSymbols

/-! A checked provider catalog contains every compatible issued signature once. -/
namespace ViveProofs.Renderer.Objects.Providers
open Vive.Core Native

private instance : LawfulBEq MethodMode where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction

private instance : LawfulBEq Foreign.Param where
  rfl := by
    intro x
    cases x <;> first | rfl | (rename_i t; exact beq_self_eq_true t)
  eq_of_beq := by
    intro x y h
    cases x <;> cases y <;> first
      | rfl
      | contradiction
      | (rename_i a b; have same : a = b := eq_of_beq h; rw [same])

private instance : LawfulBEq Provider where
  rfl := by
    intro x
    cases x <;> first | rfl | (rename_i t; exact beq_self_eq_true t)
  eq_of_beq := by
    intro x y h
    cases x <;> cases y <;> first
      | rfl
      | contradiction
      | (rename_i a b; have same : a = b := eq_of_beq h; rw [same])

abbrev Row := String × Provider
def Coherent (rows : List Row) := ∀ x ∈ rows, ∀ y ∈ rows, x.1 = y.1 → x = y
def Allowed (rule : String → Provider → Result Unit) (rows : List Row) := ∀ x ∈ rows, rule x.1 x.2 = .ok ()

private theorem fresh {xs : List Row} (hit : xs.lookup n = none) (ok : (xs.map Prod.fst).Nodup) :
    (((n,p)::xs).map Prod.fst).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,ok⟩
  intro m
  obtain ⟨x,h,e⟩ := List.mem_map.mp m
  exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hit x h)) e.symm

structure Catalog (rule : String → Provider → Result Unit) (items actual : List Row) : Prop where
  members : ∀ x, x ∈ actual ↔ x ∈ items
  distinct : (actual.map Prod.fst).Nodup
  allowed : Allowed rule actual

private theorem Catalog.original (checked : Catalog rule items actual) (same : ∀ x, x ∈ items ↔ x ∈ source) :
    Catalog rule source actual :=
  ⟨fun x => (checked.members x).trans (same x),checked.distinct,checked.allowed⟩

private def Indexed (names : Std.HashMap String Provider) (rows : List Row) :=
  ∀ key, names[key]? = rows.lookup key

private theorem Indexed.empty : Indexed {} [] := by simp [Indexed,List.lookup]

private theorem Indexed.insert (index : Indexed names seen) (n : String) (p : Provider) :
    Indexed (names.insert n p) ((n,p)::seen) := by
  intro key
  rw [Std.HashMap.getElem?_insert, List.lookup, index key]
  by_cases h : key = n
  · simp [h]
  · simp [h, Ne.symm h, beq_eq_false_iff_ne.mpr h]

private theorem scan {seen : List Row} (index : Indexed names seen)
    (valid : Allowed rule seen) (unique : (seen.map Prod.fst).Nodup)
    (ok : Provider.collect.go rule category rows seen names = .ok ps) : Catalog rule (seen ++ rows) ps := by
  induction rows generalizing seen names with
  | nil =>
    cases ok
    exact ⟨by simp,by simpa using ((List.reverse_perm _).nodup_iff.mpr unique),by simpa [Allowed] using valid⟩
  | cons item rows ih =>
    obtain ⟨n,p⟩ := item
    rw [Provider.collect.go, index n] at ok
    cases found : seen.lookup n <;> rw [found] at ok
    · obtain ⟨_,pass,ok⟩ := Result.bind_ok ok
      have allowed : Allowed rule ((n,p)::seen) := List.forall_mem_cons.mpr ⟨pass,valid⟩
      apply (ih (index.insert n p) allowed (fresh found unique) ok).original
      intro x
      simp only [List.mem_append,List.mem_cons]
      simp only [or_assoc,or_left_comm,or_comm]
    · rename_i other
      dsimp only at ok
      split at ok
      · rename_i h
        have e : other = p := eq_of_beq h
        subst other
        apply (ih index valid unique ok).original
        intro x
        have prior := Lists.lookup_mem found
        simp only [List.mem_append,List.mem_cons]
        constructor
        · rintro (h|h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h|rfl|h)
          · exact Or.inl h
          · exact Or.inl prior
          · exact Or.inr h
      · obtain ⟨_,_,err⟩ := Result.bind_ok ok
        cases err

theorem issued (ok : Provider.collect rule items category = .ok ps) : Catalog rule items ps :=
  scan Indexed.empty (by simp [Allowed]) (by simp) ok

private theorem functional {ps : List Row} (nd : (ps.map Prod.fst).Nodup) : Coherent ps := by
  induction ps with
  | nil => simp [Coherent]
  | cons p ps ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    intro x hx y hy eq
    rcases List.mem_cons.mp hx with rfl|hxt <;> rcases List.mem_cons.mp hy with rfl|hyt
    · rfl
    · exact (fresh (List.mem_map.mpr ⟨y,hyt,eq.symm⟩)).elim
    · exact (fresh (List.mem_map.mpr ⟨x,hxt,eq⟩)).elim
    · exact ih rest x hxt y hyt eq

theorem Catalog.compatible (c : Catalog rule items actual) : Allowed rule items ∧ Coherent items :=
  ⟨fun x hx => c.allowed x ((c.members x).mpr hx),fun x hx y hy eq =>
    functional c.distinct x ((c.members x).mpr hx) y ((c.members y).mpr hy) eq⟩

private theorem complete {rows seen : List Row} (index : Indexed names seen)
    (fits : Allowed rule all) (same : Coherent all) (inrows : rows ⊆ all) (inseen : seen ⊆ all) :
    ∃ ps, Provider.collect.go rule category rows seen names = .ok ps := by
  induction rows generalizing seen names with
  | nil => exact ⟨_,rfl⟩
  | cons item rows ih =>
    obtain ⟨n,p⟩ := item
    have hit := inrows (List.mem_cons_self ..)
    have pass : rule n p = .ok () := fits _ hit
    have tail : rows ⊆ all := fun _ h => inrows (List.mem_cons_of_mem _ h)
    simp only [Provider.collect.go,index n,pass]
    cases found : seen.lookup n with
    | none =>
      apply ih (index.insert n p) tail
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact hit
      · exact inseen h
    | some q =>
      have eq : q = p := congrArg Prod.snd (same (n,q) (inseen (Lists.lookup_mem found)) (n,p) hit rfl)
      subst q
      simp only [beq_self_eq_true,↓reduceIte,pure_bind]
      exact ih index tail inseen

theorem succeeds : (∃ ps, Provider.collect rule items category = .ok ps) ↔ Allowed rule items ∧ Coherent items :=
  ⟨fun ⟨_,ok⟩ => (issued ok).compatible,fun ⟨a,b⟩ => complete Indexed.empty a b (fun _ h => h) (by simp)⟩

private theorem check_eq (l : Lowering) (sym : String) :
    checkForeignSymbols l sym = (providerCalls l.graph >>= fun calls =>
      Provider.collect (l.providerRule sym).check (calls ++ l.layout.storageProviders)) := by
  unfold checkForeignSymbols
  congr 1
  funext calls
  cases calls ++ l.layout.storageProviders <;> rfl

theorem checked (h : checkForeignSymbols l sym = .ok ps) :
    ∃ calls, providerCalls l.graph = .ok calls ∧ Catalog (l.providerRule sym).check (calls ++ l.layout.storageProviders) ps := by
  rw [check_eq] at h
  obtain ⟨cs,listed,ok⟩ := Result.bind_ok h
  exact ⟨cs,listed,issued ok⟩

private theorem passed {bad : Bool} {msg : String} {next : Result Unit}
    (h : (if bad then .error msg else next) = .ok ()) : ¬bad ∧ next = .ok () := by
  split at h
  · contradiction
  · exact ⟨by assumption,h⟩

private theorem reject {α : Type} (msg : String) (k : α → Result Unit) : (throw msg >>= k) = .error msg := rfl

private theorem vacant (rule : ProviderRule) (h : rule.check name shape = .ok ()) :
    ¬rule.entries.contains name ∧ ¬rule.types.get.contains name ∧
    (HostABI.runtimeSymbol name → ∃ width, shape = .cleanup width) := by
  unfold ProviderRule.check at h
  simp only [reject,pure_bind] at h
  obtain ⟨_,h⟩ := passed h
  obtain ⟨entry,h⟩ := passed h
  obtain ⟨role,h⟩ := passed h
  obtain ⟨_,h⟩ := passed h
  obtain ⟨_,h⟩ := passed h
  refine ⟨entry,(passed h).1,?_⟩
  intro runtime
  cases shape <;> simp [runtime] at role ⊢

/-- Only the compiled disposer can claim an entry in the runtime namespace. -/
theorem runtime_disposer (h : checkForeignSymbols l sym = .ok ps) (provider : (name,p) ∈ ps)
    (runtime : HostABI.runtimeSymbol name) : ∃ width, p = .cleanup width := by
  obtain ⟨_,_,catalog⟩ := checked h
  exact (vacant _ (catalog.allowed _ provider)).2.2 runtime

theorem available {l : Lowering} (h : (l.providerRule sym).check name shape = .ok ()) :
    name ≠ sym ∧ name ∉ l.layout.typeNames := by
  obtain ⟨denied,occupied,_⟩ := vacant _ h
  change ¬(l.graph.entryIndex sym).contains name at denied
  constructor
  · intro eq
    apply denied
    unfold Checked.entryIndex
    split <;> simp [Checked.unitEntries,eq,Std.HashSet.contains_ofList]
  · intro mem
    have found : l.layout.typeIndex.contains name = true := by
      simpa [Layout.typeIndex, Layout.typeIndex.runtime, Layout.typeNames, Std.HashSet.contains_ofList] using mem
    exact occupied found

theorem checked_iff (l : Lowering) (sym : String) :
    (∃ ps, checkForeignSymbols l sym = .ok ps) ↔
    ∃ calls, providerCalls l.graph = .ok calls ∧ Allowed (l.providerRule sym).check (calls ++ l.layout.storageProviders) ∧
      Coherent (calls ++ l.layout.storageProviders) := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨calls,raw,table⟩ := checked hit
    exact ⟨calls,raw,table.compatible⟩
  · rintro ⟨_,raw,valid⟩
    obtain ⟨ps,h⟩ := succeeds.mpr valid
    exact ⟨ps,by rw [check_eq,raw]; exact h⟩

theorem selected_type (h : checkForeignSymbols l sym = .ok ps) (provider : (name,p) ∈ ps)
    (decl : t ∈ l.layout.types) : name ≠ l.layout.ctype t := by
  obtain ⟨_,_,c⟩ := checked h
  intro e
  exact (available (c.allowed _ provider)).2 (List.mem_append_right _ (List.mem_map.mpr ⟨t,decl,e.symm⟩))

/-- Every declared call and allocator operation contributes its complete parameter
    contract. The issued prototypes are unique by name and clear of type names. -/
theorem callable (ok : Native.prepareCallable g proc sym nested value policy options workspace binding host = .ok entry) :
    ∃ calls, providerCalls entry.lowering.graph = .ok calls ∧
      Catalog (entry.lowering.providerRule sym).check (calls ++ entry.lowering.layout.storageProviders) entry.providers ∧
      ∀ row ∈ entry.providers, row.1 ≠ sym ∧ row.1 ∉ entry.lowering.layout.typeNames := by
  obtain ⟨calls,listed,c⟩ := checked (Names.callable ok).2
  exact ⟨calls,listed,c,fun x hx => available (c.allowed x hx)⟩

end ViveProofs.Renderer.Objects.Providers
