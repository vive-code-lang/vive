-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Clone

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

open Vive.Compiler.Package (Member retainedMember? link)

structure Content (m : Member) : Prop where
  signature : Printed m.signature
  packed : ∀ b, m.body = some b → HeaderForm b.decl

def Offered (u : Image) := ∀ m ∈ u.members, Content m
def Supplies (us : List Image) := ∀ u ∈ us, Offered u

private theorem printed (d : Proc) : Printed (procedure d) := congrArg Proc.body (procedure_stable d)

theorem offered (u : Image) : Offered (image u) := by
  rintro _ mem
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨printed _,?_⟩
  intro b hit _
  change m.body.map body = _ at hit
  cases found : m.body <;> rw [found] at hit
  · contradiction
  cases hit
  exact printed _

theorem inputs (h : Serialized us) : Supplies us := by
  intro u m
  obtain ⟨_,read⟩ := h u m
  rw [←image_fixed read]
  exact offered u

private theorem member_at (xs : List Member) (ok : ∀ m ∈ xs, Content m) (r : Member.retain? xs = some a) :
    Content a := by
  cases xs with
  | nil => contradiction
  | cons m xs =>
    cases r
    refine ⟨(ok m (.head _)).signature,?_⟩
    intro b h
    change (m::xs).findSome? (·.body) = some b at h
    obtain ⟨from_,mem,used⟩ := List.exists_of_findSome?_eq_some h
    exact (ok from_ mem).packed _ used

private theorem retained (h : Supplies us) (find : retainedMember? (Loaded.members us) n = some m) : Content m := by
  refine member_at _ ?_ find
  intro v hit
  obtain ⟨u,m,loc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hit).1
  exact h u m v loc

private theorem installed (good : Content m) (u : Image) (pool : Compiler.ByteLiterals.Pool) :
    HeaderForm (Loaded.restored u pool m).decl := by
  unfold Loaded.restored Loaded.opened
  cases found : m.body with
  | none => exact fun _ => good.signature
  | some b => exact good.packed b found

theorem offered_link (give : Supplies us) (linked : link us = .ok g) : Headers g := by
  intro name q hit special
  obtain ⟨u,pool,h⟩ := Loaded.linked linked
  rw [Instances.procedure_iff,h.find] at hit
  cases row : retainedMember? (Loaded.members us) name <;> rw [row] at hit
  · contradiction
  cases hit
  exact installed (retained give row) u pool special

end ViveProofs.Packages.Codec.Select
