-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.LocalUnits
import ViveProofs.Effects.Package.Claims.Labels
import ViveProofs.Inference.Package.Workers.Resolve

/-! A callable declaration under an unqualified source label has
    either a canonical shared key or a file-private key. Under one
    package identity, equal keys imply equal modules and labels. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface
open Vive.Surface.Package
open LocalUnits (Bindings bindFrame)
open Symbols (Simple)
open Std (HashMap)
abbrev Names := HashMap String String

def Encoded (m : Interface) (p : String) (names : Names) :=
  ∀ (k v : String), names[k]? = some v → v = unitSymbol m p k

theorem Encoded.empty : Encoded m p {} := by simp [Encoded]

theorem Encoded.insert (base : Encoded m p table) (n : String) : Encoded m p (table.insert n (unitSymbol m p n)) := by
  intro k v read
  rw [HashMap.getElem?_insert] at read
  split at read
  · rename_i eq
    cases eq_of_beq eq
    exact (Option.some.inj read).symm
  · exact base k v read

def Own (m : Interface) (k : String) := k ∈ m.members ∨ k ∈ m.schemes ∨ k ∈ m.core

def Procedure (d : Decl) := ∃ f, d.value = .function f

private theorem source {xs : List Decl} {table : Names} {act : Decl → Names → Id (ForInStep Names)}
    (step : ∀ x a, ∃ b, act x a = .yield b ∧ (Encoded m p a → Encoded m p b) ∧
      (∀ k ∈ a, k ∈ b) ∧ (Procedure x → Own m x.name.text ∨ x.name.text ∈ b))
    (before : Encoded m p table) :
    let out := Id.run (forIn xs table act)
    Encoded m p out ∧ (∀ k ∈ table, k ∈ out) ∧ ∀ d ∈ xs, Procedure d → Own m d.name.text ∨ d.name.text ∈ out := by
  induction xs generalizing table with
  | nil => exact ⟨before,fun _ => id,by simp⟩
  | cons x xs ih =>
    obtain ⟨state,eq,good,past,has⟩ := step x table
    obtain ⟨bound,retain,rest⟩ := ih (good before)
    rw [List.forIn_cons,eq]
    exact ⟨bound,fun k h => retain k (past k h),
      List.forall_mem_cons.mpr ⟨fun fn => (has fn).imp_right (retain _),rest⟩⟩

private theorem maps (m p u) :
    Encoded m p (unitNames m p u) ∧ ∀ d ∈ u.declarations, Procedure d → Own m d.name.text ∨ d.name.text ∈ unitNames m p u := by
  unfold unitNames
  simp only [bind_pure,←Array.forIn_toList]
  have wrap {f : Decl → Names → Id (ForInStep Names)}
      (step : ∀ x a, ∃ b, f x a = .yield b ∧ (Encoded m p a → Encoded m p b) ∧
        (∀ k ∈ a, k ∈ b) ∧ (Procedure x → Own m x.name.text ∨ x.name.text ∈ b)) :
      let out := Id.run (forIn u.declarations.toList {} f)
      Encoded m p out ∧ ∀ d ∈ u.declarations, Procedure d → Own m d.name.text ∨ d.name.text ∈ out :=
    let ⟨ok,_,seen⟩ := source step .empty
    ⟨ok,fun d h => seen d (Array.mem_toList.mpr h)⟩
  apply wrap
  intro d table
  by_cases proc : Procedure d
  · obtain ⟨fn,eq⟩ := proc
    simp only [eq,↓reduceIte]
    split
    · rename_i shared
      have has : Own m d.name.text := by simpa [Own,HashMap.mem_iff_contains,or_assoc] using shared
      exact ⟨table,rfl,id,fun _ => id,fun _ => .inl has⟩
    · exact ⟨_,rfl,fun h => h.insert _,fun k h => by simp [h],fun _ => .inr (by simp)⟩
  · have notfn : (d.value matches .function ..) = false := by
      cases eq : d.value <;> try rfl
      exact (proc ⟨_,eq⟩).elim
    cases eq : d.value <;> simp only [eq,Bool.false_eq_true,↓reduceIte] at notfn ⊢ <;> try contradiction
    all_goals exact ⟨table,rfl,id,fun _ => id,fun h => (proc h).elim⟩

private theorem frame {xs : List (Decl × String)} (state : Bindings) (h : Encoded m p state.calls) :
    Encoded m p (xs.foldl (bindFrame m p) state).calls := by
  induction xs generalizing state with
  | nil => exact h
  | cons x xs ih => apply ih; exact h.insert _

theorem call_names (m p xs before) : Encoded m p (LocalUnits.bindings m p xs before).calls := by
  rw [LocalUnits.bindings,←Array.foldl_toList]
  exact frame _ .empty

private def add (ns : Names) (x : String × String) := ns.insert x.1 x.2

private theorem overlay {xs : List (String × String)} {ns : Names} (base : Encoded m p ns)
    (all_ : ∀ a ∈ xs, a.2 = unitSymbol m p a.1) :
    Encoded m p (xs.foldl add ns) ∧ ∀ n ∈ ns, n ∈ xs.foldl add ns := by
  induction xs generalizing ns with
  | nil => exact ⟨base,fun _ => id⟩
  | cons x xs ih =>
    have fresh : Encoded m p (add ns x) := by rw [add,all_ x (.head _)]; exact base.insert _
    obtain ⟨sound,keep⟩ := ih fresh (fun a h => all_ a (.tail _ h))
    exact ⟨sound,fun n old => keep n (by simp [add,old])⟩

theorem context (valid : Encoded m p frames) :
    let ctx := linkContext scope m p u frames
    Encoded m p ctx.privateNames ∧ ∀ d ∈ u.declarations, Procedure d → Own m d.name.text ∨ d.name.text ∈ ctx.privateNames := by
  dsimp only [linkContext]
  rw [HashMap.fold_eq_foldl_toList]
  obtain ⟨sound,already⟩ := maps m p u
  obtain ⟨all_,keep⟩ := overlay (xs := frames.toList) sound (fun (k,v) h => valid _ _ (HashMap.mem_toList_iff_getElem?_eq_some.mp h))
  exact ⟨all_,fun d h fn => (already d h fn).imp_right (keep _)⟩

end ViveProofs.Effects.Package.Claims
