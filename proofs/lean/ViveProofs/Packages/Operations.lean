-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderAuthorities
import Vive.Analysis.Reachable.IndexedExact
import ViveProofs.Packages.Dependencies

/-! The report propagates only direct sources. A query then intersects
    forward reachability with the workers that can reach a provider. -/
namespace ViveProofs.Packages.Operations

open Vive.Compiler.ProviderContract (Links outgoing providers)
open Vive.Compiler.Package.Dependencies (names Row)
open Vive.Analysis.Reachable (visit visit_exact Path)
open Dependencies (strings Inherits)

variable (nodes : List α) (name : α -> String) (children : α -> List String)
  (direct role : String -> Bool)

private def Calls (x y : String) := ∃ e ∈ nodes, name e = x ∧ y ∈ children e
private def Source (x : String) := x ∈ nodes.map name ∧ direct x

private theorem edges (x y : String) :
    y ∈ (outgoing nodes name children).getD x [] ↔ Calls nodes name children x y := by
  induction nodes using fromLast with
  | nil => simp [outgoing,Calls]
  | append_singleton nodes e ih =>
    unfold outgoing at ih ⊢
    simp only [List.reverseAux_eq] at ih
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,Std.HashMap.getD_alter]
    by_cases eq : name e = x
    · simp only [eq,beq_self_eq_true,↓reduceIte,Option.getD_some,List.reverseAux_eq,
        List.mem_append,List.mem_reverse,←Std.HashMap.getD_eq_getD_getElem?,ih]
      simp [Calls,eq,or_and_right,exists_or,or_comm]
    · simpa [eq,Ne.symm eq,Calls,or_and_right,exists_or] using ih

private def row (e : α) : Row (List String) :=
  ⟨name e,children e,if direct (name e) then [name e] else []⟩

private theorem seed (x key : String) :
    key ∈ Dependencies.seed names (nodes.map (row name children direct)) x ↔
      key = x ∧ Source nodes name direct x := by
  induction nodes using fromLast with
  | nil => simp [Dependencies.seed,names,Source]
  | append_singleton nodes e ih =>
    unfold Dependencies.seed at ih ⊢
    rw [List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil]
    by_cases same : name e = x
    · by_cases hit : direct x
      · simp [row,same,hit,names,Source]
      · simp [row,same,hit,names,Source] at ih ⊢; exact ih
    · simpa [row,same,Ne.symm same,Source] using ih

private theorem provider (key n : String) :
    key ∈ (providers nodes name children direct).getD n [] ↔
      Inherits (Calls nodes name children) (fun x => key = x ∧ Source nodes name direct x) n := by
  have answer := strings.analyze nodes (row name children direct) key n
  refine answer.trans (Inherits.congr ?_ (fun x => seed nodes name children direct x key))
  intro x y
  constructor
  · rintro ⟨r,hr,eq,h⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact ⟨e,he,eq,h⟩
  · rintro ⟨e,he,eq,h⟩
    exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,eq,h⟩

private theorem active (n : String) :
    (providers nodes name children direct).getD n [] ≠ [] ↔
      Inherits (Calls nodes name children) (Source nodes name direct) n := by
  constructor
  · intro live
    obtain ⟨key,h⟩ := List.exists_mem_of_ne_nil _ live
    have path := (provider nodes name children direct key n).mp h
    clear h live
    induction path with
    | own p => exact .own p.2
    | call edge _ ih => exact .call edge ih
  · intro path
    induction path with
    | @own x h => exact List.ne_nil_of_mem ((provider nodes name children direct x x).mpr (.own ⟨rfl,h⟩))
    | call edge _ ih =>
      obtain ⟨k,h⟩ := List.exists_mem_of_ne_nil _ ih
      exact List.ne_nil_of_mem ((provider nodes name children direct k _).mpr
        (.call edge ((provider nodes name children direct k _).mp h)))

/-- A path ends at a direct source or at a worker with a public
    operation that also has a path to a source. -/
def Needs (role : String -> Bool) (calls : String -> String -> Prop) (source : String -> Prop) (key : String) :=
  Inherits calls fun n => key = n ∧ (source n ∨ role n ∧ Inherits calls source n)

private theorem forward (key n : String) (p : String -> Prop) :
    Inherits (Calls nodes name children) (fun x => key = x ∧ p x) n ↔
      key ∈ (visit (outgoing nodes name children) {} [n]).toList ∧ p key := by
  let graph := outgoing nodes name children
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,visit_exact]
  constructor
  · intro h
    suffices ∀ x, Inherits (Calls nodes name children) (fun y => key = y ∧ p y) x ->
        Path graph (· ∈ [n]) x -> Path graph (· ∈ [n]) key ∧ p key from this n h (.start (by simp))
    intro x path
    induction path with
    | own claim => cases claim.1; exact fun reached => ⟨reached,claim.2⟩
    | call via _ ih => exact fun reached => ih (.follow reached ((edges nodes name children _ _).mpr via))
  · rintro ⟨seen,claim⟩
    suffices ∀ x, Path graph (· ∈ [n]) x -> ∀ goal : String -> Prop,
        Inherits (Calls nodes name children) goal x -> Inherits (Calls nodes name children) goal n from
      this key seen _ (.own ⟨rfl,claim⟩)
    intro x path
    induction path with
    | start hit => cases List.mem_singleton.mp hit; exact fun _ h => h
    | follow _ via ih => exact fun goal h => ih goal (.call ((edges nodes name children _ _).mp via) h)

/-- Exact for the executable provider and role queries, including cycles
    and repeated keys. Each query starts after type selection. -/
theorem paths (key n : String) :
    key ∈ Vive.Compiler.ProviderContract.paths (outgoing nodes name children)
      (providers nodes name children direct) direct role n ↔
      Needs role (fun x y => ∃ e ∈ nodes, name e = x ∧ y ∈ children e)
        (fun x => x ∈ nodes.map name ∧ direct x) key n := by
  change _ ↔ Needs role (Calls nodes name children) (Source nodes name direct) key n
  unfold Needs Vive.Compiler.ProviderContract.paths
  rw [forward,List.mem_filter]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    active nodes name children direct]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨pub | pub,live⟩
    · left
      cases live with
      | own h => exact h
      | call via _ =>
        obtain ⟨e,hit,eq,_⟩ := via
        exact ⟨List.mem_map.mpr ⟨e,hit,eq⟩,pub⟩
    · exact .inr ⟨pub,live⟩
  · rintro (h | ⟨pub,live⟩)
    · exact ⟨.inl h.2,.own h⟩
    · exact ⟨.inr pub,live⟩

end ViveProofs.Packages.Operations
