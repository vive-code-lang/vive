-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.LocalUnits
import ViveProofs.Effects.Link.Distinct

/-! Each physical implementation claim has its original module,
    file and declaration. The production map stores the lexical site
    and refuses a second claim under the same physical key. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Std (HashMap)
open Vive.Core.Result (bind_ok)

abbrev Table := HashMap String String

structure Claim where
  owner : Interface
  file : InputFile
  decl : Decl

def Claim.key (c : Claim) := memberName c.owner.package c.owner.name c.decl.name.text
def Claim.site (c : Claim) := s!"{c.file.disk}:{c.decl.name.line}"

def Listed (xs : List Claim) (k v : String) := ∃ c ∈ xs, c.key = k ∧ c.site = v

structure Writes (base : Table) (xs : List Claim) (out : Table) : Prop where
  fresh : ∀ c ∈ xs, base[c.key]? = none
  distinct : (xs.map Claim.key).Nodup
  lookup : ∀ (k v : String), out[k]? = some v ↔ base[k]? = some v ∨ Listed xs k v

theorem Writes.refl : Writes s [] s := ⟨by simp,by simp,by simp [Listed]⟩

theorem Writes.member (h : Writes base xs out) (mem : c ∈ xs) : out[c.key]? = some c.site :=
  (h.lookup _ _).mpr (.inr ⟨c,mem,rfl,rfl⟩)

theorem Writes.unique (w : Writes base xs out) (a : c ∈ xs) (b : d ∈ xs) (same : c.key = d.key) : c = d :=
  Link.unique_key _ _ w.distinct a b same

private theorem listed_append : Listed (xs++ys) k v ↔ Listed xs k v ∨ Listed ys k v := by
  simp [Listed,or_and_right,exists_or]

theorem Writes.append (h : Writes base xs mid) (q : Writes mid ys out) : Writes base (xs++ys) out := by
  constructor
  · intro c mem
    rcases List.mem_append.mp mem with old | new_
    · exact h.fresh c old
    cases key_ : base[c.key]?
    · rfl
    have kept := (h.lookup _ _).mpr (.inl key_)
    rw [q.fresh c new_] at kept
    cases kept
  · rw [List.map_append,List.Nodup,List.pairwise_append]
    refine ⟨h.distinct,q.distinct,?_⟩
    intro a m b n same
    obtain ⟨ca,left,rfl⟩ := List.mem_map.mp m
    obtain ⟨cb,right,rfl⟩ := List.mem_map.mp n
    have known := h.member left
    rw [same,q.fresh _ right] at known
    cases known
  intro k v
  rw [q.lookup,h.lookup,listed_append,or_assoc]

theorem writes_fold {xs : Array α} {action : β → α → Result β} (table : β → Table) (items : α → List Claim)
    (step : ∀ a x b, action a x = .ok b → Writes (table a) (items x) (table b))
    (ok : xs.foldlM action s = .ok out) : Writes (table s) (xs.toList.flatMap items) (table out) := by
  rw [←Array.foldlM_toList] at ok
  generalize xs.toList = ys at ok ⊢
  induction ys generalizing s with
  | nil => cases ok; exact .refl
  | cons y ys ih =>
    obtain ⟨_,done_,ok⟩ := bind_ok ok
    rw [List.flatMap_cons]
    exact (step _ _ _ done_).append (ih ok)

theorem claimed {c : Claim}
    (ok : claim base c.owner c.decl.name.text c.file.disk c.decl.name.line = .ok out) : Writes base [c] out := by
  unfold claim at ok
  dsimp only at ok
  cases off : base[c.key]? with
  | some old => unfold Claim.key at off; rw [off] at ok; contradiction
  | none =>
    have clear := off
    unfold Claim.key at off
    rw [off] at ok
    have installed : base.insert c.key c.site = out := Except.ok.inj ok
    rw [←installed]
    refine ⟨by simpa using clear,by simp,?_⟩
    intro k v
    by_cases match_ : c.key = k
    · subst k
      simp [clear,Listed]
    · simp [HashMap.getElem?_insert,match_,Listed]

end ViveProofs.Effects.Package.Claims
