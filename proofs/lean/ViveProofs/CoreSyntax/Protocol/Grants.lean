-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Listing

/-! Exact correspondence between written protocol markers and
    inspected authority. Any accepted marker list is a permutation
    of the reading's canonical spelling with all required imports. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax
open Vive.Std.Primitives (grants)
open Vive.Core.IR (Grants)
open Header (bind_iff)

private theorem states : signaturePart imports words = .ok (rest_,a,p) ↔
    markers imports words = .ok (rest_,a.map publicationName,p.map transactionName) := by
  have pub {v} {arg : Option String} : arg.mapM publication = .ok v ↔ arg = v.map publicationName :=
    optional (fun _ _ => publication_iff)
  have txn {u} {arg : Option String} : arg.mapM transaction = .ok u ↔ arg = u.map transactionName :=
    optional (fun _ _ => transaction_iff)
  simp only [signaturePart,bind_iff,pub,txn,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,mk,_,rfl,_,rfl,rfl,rfl,rfl⟩; exact mk
  · intro h; exact ⟨_,_,_,h,a,rfl,p,rfl,rfl,rfl,rfl⟩

private theorem picked : grants imports ws = .ok g ↔ ∃ slots, Reads imports ws slots g.ends
    (g.publication.map publicationName) (g.transaction.map transactionName) := by
  simp only [grants,bind_iff,states,Prod.exists,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨rest_,p,t,h,slots,ends,found,rfl⟩
    exact ⟨slots,rest_,h,found⟩
  · rintro ⟨slots,rest_,h,found⟩
    exact ⟨rest_,_,_,h,slots,_,found,rfl⟩

def Written (imports : List Library) (ws : List String) (g : Grants) :=
  ws.Perm (grantWords g) ∧ Required imports g

theorem grants_iff (h : Only ws) : grants imports ws = .ok g ↔ Written imports ws g := by
  rw [picked]
  simp only [reads_iff h,←grantWords_eq,Written,Required,Available,need,Option.isSome_map]
  simp

theorem written (w : Written imports ws g) : grants imports ws = .ok g := by
  have all : Only (grantWords g) := by rw [grantWords_eq]; exact only_listing _ _ _
  apply (grants_iff (fun _ mem => all _ (w.1.mem_iff.mp mem))).mpr w

theorem roundtrip : grants imports (grantWords g) = .ok g ↔ Required imports g := by
  have all : Only (grantWords g) := by rw [grantWords_eq]; exact only_listing _ _ _
  simp [grants_iff all,Written]

theorem reorder (only : Only xs) (p : xs.Perm ys) : grants imports xs = .ok g ↔ grants imports ys = .ok g := by
  have also : Only ys := fun _ m => only _ (p.mem_iff.mpr m)
  rw [grants_iff only,grants_iff also]
  exact ⟨fun h => ⟨p.symm.trans h.1,h.2⟩,fun h => ⟨p.trans h.1,h.2⟩⟩

theorem available (g : Grants) : Required Library.all g := by simp [Required,Available,need,channel,Library.all]

theorem exact_identity : (grantWords g).Perm (grantWords h) ↔ g = h := by
  constructor
  · intro order
    have x := roundtrip.mpr (available g)
    have y := written ⟨order,available h⟩
    exact Except.ok.inj (x.symm.trans y)
  · rintro rfl
    exact .refl _

theorem scope (only : Only ws) (scope : imported ⊆ bigger) (h : grants imported ws = .ok g) :
    grants bigger ws = .ok g := by
  obtain ⟨same,ch,pub,txn⟩ := (grants_iff only).mp h
  exact written ⟨same,fun b => scope (ch b),fun b => scope (pub b),fun b => scope (txn b)⟩

end ViveProofs.CoreSyntax.Protocol

