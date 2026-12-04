-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Adds
import ViveProofs.Surface.Layout.Representation.Nesting

/-! The range producer appends exactly the declared constraints.
    Its recursive descent terminates on the checked aggregate graph. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

open Representation (Nested record_inside variant_inside)
open Package.WordRanges (append)

private def collect (e : TypeEnv) (edge : String) (off : Nat) (gs : Guards) (fs : Array Field) (init : Rows) :=
  fs.foldlM (fun acc f => Package.WordRanges.append e edge f.type (off+f.offset) gs acc) init

private def close (e : TypeEnv) (edge : String) (off width : Nat) (gs : Guards) (acc : Rows) (a : Arm) : Option Rows := do
  let vals ← collect e edge off (selected gs off a) a.fields acc
  return pad a.width width edge off (selected gs off a) vals

private def Ready (e : TypeEnv) (edge : String) (ty : Ty) :=
  ∀ off gs, Adds (Package.WordRanges.append e edge ty off gs) (emitted e edge ty off gs)

private theorem collect_adds (fs : Array Field) (next : ∀ f ∈ fs, Ready e edge f.type) :
    Adds (collect e edge off gs fs) (parts (emitted e edge) off gs fs) := by
  unfold collect parts
  apply Adds.fold
  exact fun x hit => next x hit _ _

private theorem close_adds (a : Arm) (next : ∀ f ∈ a.fields, Ready e edge f.type) :
    Adds (fun q => close e edge off width gs q a) (payload (emitted e edge) edge off width gs a) :=
  (collect_adds _ next).then_ pad_adds

private theorem arms_adds (as : Array Arm) (next : ∀ a ∈ as, ∀ f ∈ a.fields, Ready e edge f.type) :
    Adds (fun q => as.foldlM (close e edge off (span as) gs) (bound 0 (Int.ofNat (as.size-1)) edge off gs q))
      (variants (emitted e edge) edge off gs as) := by
  unfold variants
  let bs := close e edge off (span as) gs
  have all : Adds (fun q => as.foldlM bs q) (as.toList.flatMap (payload (emitted e edge) edge off (span as) gs)) :=
    Adds.fold as fun a h => close_adds a (next a h)
  exact bound_adds.then_ all

private theorem step (next : ∀ t, Nested e t ty → Ready e edge t) :
    Adds (Package.WordRanges.append e edge ty off gs) (describe e edge (emitted e edge) ty off gs) := by
  intro acc
  rw [Package.WordRanges.append,describe,form]
  by_cases owner : (Ownership.coreType? e ty).isSome
  · simp only [if_pos owner];exact Adds.empty acc
  simp only [if_neg owner]
  cases limits e ty with
  | some p => cases p;exact bound_adds acc
  | none =>
    dsimp only
    by_cases rec_ : e.isRecord ty
    · simp only [if_pos rec_]
      exact collect_adds _ (fun _ f => next _ (record_inside rec_ f)) acc
    simp only [if_neg rec_]
    by_cases tag : e.isOutcome ty
    · simp only [if_pos tag]
      exact arms_adds _ (fun _ a _ f => next _ (variant_inside (Bool.eq_false_iff.mpr rec_) a f)) acc
    simp only [if_neg tag]
    exact Adds.empty acc

def Equation (e : TypeEnv) (edge : String) (get : Generator) := ∀ t off gs, get t off gs = describe e edge get t off gs

theorem append_spec (wf : WellFounded (Nested e)) (edge : String) (t : Ty) (off : Nat) (gs : Guards) :
    emitted e edge t off gs = describe e edge (emitted e edge) t off gs ∧
      Adds (Package.WordRanges.append e edge t off gs) (emitted e edge t off gs) := by
  induction t using wf.induction generalizing off gs with
  | h t ih =>
    have add := step (off := off) (gs := gs) (fun n m a b => (ih n m a b).2)
    have read : emitted e edge t off gs = describe e edge (emitted e edge) t off gs := by
      change ((Package.WordRanges.append e edge t off gs #[]).getD #[]).toList = _
      rw [add #[]]
      simp
    exact ⟨read,read.symm ▸ add⟩

theorem generated (h : Representation.Certified e) (edge : String) : Equation e edge (emitted e edge) :=
  fun _ _ _ => (append_spec h.nesting edge _ _ _).1

end ViveProofs.Surface.Layout.Contracts
