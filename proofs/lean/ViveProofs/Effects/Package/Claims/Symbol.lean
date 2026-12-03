-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Keys

namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Symbols (Simple)
open Std (HashMap)

def Symbol (m : Interface) (p raw key_ : String) := key_ = key m raw ∨ key_ = unitSymbol m p raw

private theorem wider (m : Interface) : m.origin ≠ m.package := by
  intro eq
  have h := congrArg String.length eq
  simp [Interface.origin] at h

theorem Symbol.same (a : Symbol m p n k) (b : Symbol u q label k) (pkg : m.package = u.package) :
    m.name = u.name ∧ n = label := by
  rcases a with own|priv <;> rcases b with other|file
  · exact (member_name_iff.mp (own.symm.trans other)).2
  · have eq := (member_name_iff.mp (own.symm.trans file)).1
    exact (wider u (eq.symm.trans pkg)).elim
  · have eq := (member_name_iff.mp (priv.symm.trans other)).1
    exact (wider m (eq.trans pkg.symm)).elim
  · obtain ⟨name,_,eq⟩ := member_name_iff.mp (priv.symm.trans file)
    exact ⟨origin_name pkg name,eq⟩

abbrev Context := Vive.Surface.Package.Names

private theorem plain (simple : Simple t.text) (read : Vive.Surface.Package.Names.resolve ctx t = .ok label) :
    label.text = ctx.local t.text := by
  have h := Inference.Package.Workers.unqualified simple
  unfold Vive.Surface.Package.Names.resolve at read
  by_cases hidden : t.text.startsWith "mixed_" && ctx.local t.text == t.text
  · rw [if_pos hidden] at read; contradiction
  simp only [if_neg hidden,pure_bind,h] at read
  cases id_ : ctx.privateNames[t.text]? <;> rw [id_] at read <;> cases read
  · rfl
  · simp [Vive.Surface.Package.Names.local,id_,Id.run]

private theorem allocated (core : Catalog.Canonical m) (enough : Own m n)
    (missing : (m.types.contains n || m.members.contains n || m.schemes.contains n) ≠ true) :
    m.core.getD n n = key m n := by
  simp only [Bool.or_eq_true,ne_eq,not_or,←HashMap.mem_iff_contains] at missing
  have hit : n ∈ m.core := (enough.resolve_left missing.1.2).resolve_left missing.2
  have found := HashMap.getElem?_eq_some_getElem (h' := hit)
  rw [HashMap.getD_eq_getD_getElem?,found]
  exact core _ _ found

theorem classify (ctx : Context) (encoded : Encoded ctx.owner ctx.file ctx.privateNames) (canon : Catalog.Canonical ctx.owner)
    (raw : Own ctx.owner n ∨ n ∈ ctx.privateNames) : Symbol ctx.owner ctx.file n (ctx.local n) := by
  unfold Vive.Surface.Package.Names.local
  cases hit : ctx.privateNames[n]?
  · have exists_ : Own ctx.owner n := raw.resolve_right (by simpa using hit)
    split
    · exact .inl rfl
    · exact .inl (allocated canon exists_ (by assumption))
  · exact .inr (encoded _ _ hit)

theorem symbol (framework : Encoded m file frames) (known : Catalog.Canonical m) (simple : Simple d.name.text)
    (input : d ∈ u.declarations) (kind : Procedure d ∨ d.name.text ∈ m.members)
    (read : (linkContext scope m file u frames).resolve d.name = .ok name) :
    Symbol m file d.name.text name.text := by
  obtain ⟨enc,more⟩ := context (scope := scope) (u := u) framework
  rw [plain simple read]
  apply classify (linkContext scope m file u frames) enc known
  rcases kind with proc | shared
  · exact more d input proc
  · exact .inl (.inl shared)

end ViveProofs.Effects.Package.Claims
