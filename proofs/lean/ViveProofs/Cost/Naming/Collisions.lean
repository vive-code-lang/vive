-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Mapping

/-! The exact condition for unique published symbols is that the target name is distinct from any preserved helper. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Surface.Export.Symbols

abbrev table (a : Policy) (imports : Inventory) (root pub : String) (xs : List String) :=
  (number a imports root pub xs).names

def resolve (map : Std.HashMap String String) (n : String) := map.getD n n

theorem resolve_known (h : map[n]? = some key) : resolve map n = key := by
  simp [resolve,Std.HashMap.getD_eq_getD_getElem?,h]

theorem resolve_unknown (h : map[n]? = none) : resolve map n = n := by
  simp [resolve,Std.HashMap.getD_eq_getD_getElem?,h]

def Protected (a : Policy) (root name : String) := name ≠ root ∧ a name

theorem unmapped {name : String} (mem : name ∈ order) :
    (table a imports root pub order)[name]? = none ↔ Protected a root name := by
  have dom := domain (policy:=a) (imports:=imports) (root:=root) (target:=pub) (order:=order) name
  simp only [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,mem,true_and] at dom
  cases e : (table a imports root pub order)[name]? <;> by_cases hh : name = root <;> simp_all [Protected]

theorem root_name (a : Policy) (imports : Inventory) (root target : String) (names : List String) :
    resolve (table a imports root target names) root = target := resolve_known (mapping ..).publicName

theorem protected_name (seen : n ∈ order) (p : Protected a root n) :
    resolve (table a imports root target order) n = n := resolve_unknown ((unmapped seen).mpr p)

theorem generated_name (seen : n ∈ order) (other : n ≠ root) (fresh : ¬a n) :
    ∃ j, 1 ≤ j ∧ j < (number a imports root target order).serial ∧
      resolve (table a imports root target order) n = candidate "surface_fn_" j ∧
      candidate "surface_fn_" j ∉ reserved a imports target order := by
  cases e : (table a imports root target order)[n]? with
  | none => exact (fresh ((unmapped seen).mp e).2).elim
  | some k =>
    obtain ⟨j,lo,hi,rfl,safe⟩ := (mapping ..).created n _ other e
    exact ⟨j,lo,hi,resolve_known e,safe⟩

/-- The only potential clash is a public name used verbatim by a kept helper. -/
def Compatible (a : Policy) (root target : String) (order : List String) :=
  ∀ n ∈ order, Protected a root n → n ≠ target

private theorem clash {x : String} (allowed : Compatible a root target order)
    (renamed : (table a imports root target order)[x]? = some y) (mem : y ∈ order)
    (kept : Protected a root y) : False := by
  have facts := mapping a imports root target order
  by_cases public_ : x = root
  · subst x
    exact allowed y mem kept (Option.some.inj (renamed.symm.trans facts.publicName))
  obtain ⟨_,_,_,_,free⟩ := facts.created _ _ public_ renamed
  exact free ((reserved_iff y).mpr (.inr (.inr ⟨mem,kept.2⟩)))

def InjectiveOn (f : String→String) (xs : List String) :=
  ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y

theorem injective (allowed : Compatible a root target order) :
    InjectiveOn (resolve (table a imports root target order)) order := by
  intro x hx y hy eq
  cases u : (table a imports root target order)[x]? <;> cases v : (table a imports root target order)[y]?
  · rw [resolve_unknown u,resolve_unknown v] at eq; exact eq
  · rw [resolve_unknown u,resolve_known v] at eq
    rw [←eq] at v
    exact (clash allowed v hx ((unmapped hx).mp u)).elim
  · rw [resolve_known u,resolve_unknown v] at eq
    rw [eq] at u
    exact (clash allowed u hy ((unmapped hy).mp v)).elim
  rw [resolve_known u,resolve_known v] at eq
  rw [eq] at u
  exact (mapping ..).unique _ _ _ u v

theorem distinct_iff (member : root ∈ order) :
    InjectiveOn (resolve (table a imports root target order)) order ↔ Compatible a root target order := by
  refine ⟨fun h n mem kept same=>kept.1 (h _ mem _ member ?_),injective⟩
  rw [root_name,protected_name mem kept]
  exact same

theorem InjectiveOn.nodup (unique : InjectiveOn f xs) (once : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp once
    have sub : InjectiveOn f xs := fun a ha b hb=>unique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    refine List.nodup_cons.mpr ⟨fun mem=>?_,ih sub nodup⟩
    obtain ⟨y,here,eq⟩ := List.mem_map.mp mem
    have same := unique y (List.mem_cons_of_mem _ here) x List.mem_cons_self eq
    exact absent (same ▸ here)

theorem injective_of_nodup {f : String→String} (once : (xs.map f).Nodup) : InjectiveOn f xs := by
  induction xs with
  | nil => simp [InjectiveOn]
  | cons x xs ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp once
    intro a ha b hb same
    rcases List.mem_cons.mp ha with rfl | pa <;> rcases List.mem_cons.mp hb with rfl | pb
    · rfl
    · exact (absent (List.mem_map.mpr ⟨_,pb,same.symm⟩)).elim
    · exact (absent (List.mem_map.mpr ⟨_,pa,same⟩)).elim
    exact ih nodup _ pa _ pb same

end ViveProofs.Cost.Naming
