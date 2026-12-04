-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Family
import Vive.Compiler.Correspondence.Alignment

/-! Transfer arbitrary provider responses through a whole-frame
    correspondence. Every ordinary return supplies the same slots,
    memory and host state. Both graphs identify the same native leaf. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference

private theorem names {p q : Checked} {cert : Alignment.Certificate p q root} (h : Alignment.certify p q root = .ok cert) :
    cert.names = p.procs.map (·.decl.name) := by
  unfold Alignment.certify at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,done⟩ := Result.bind_ok h
    cases done; rfl
  · cases h

def Covers (p q : Checked) := ∀ {n a}, p.findProc? n = some a →
  ∃ b, q.findProc? n = some b ∧ a.decl.nativeLeaf = b.decl.nativeLeaf ∧ Nonempty (Alignment.Certificate p q n)

private theorem allNames (proof : Alignment.certify p q root = .ok c) : Covers p q := by
  intro n a found
  have hit : n ∈ c.names := by
    rw [names proof]
    rw [Checked.findProc?_eq] at found
    have key := List.find?_some found
    exact List.mem_map.mpr ⟨a,List.mem_of_find?_eq_some found,by simpa using key⟩
  obtain ⟨_,b,sel,lookup,pair⟩ := c.lookup n hit
  cases Option.some.inj (sel.symm.trans found)
  exact ⟨b,lookup,pair.header.2.1,⟨⟨c.names,hit,c.lookup⟩⟩⟩

private theorem chosen {p : Checked} (h : Machine.findProc p n = .ok q) : p.findProc? n = some q := by
  simpa using Provider.resolved h

private theorem Covers.transfer (covers : Covers p q) (used : Lexical.Owned.External p policy oracle n args m x ok slots out z) :
    Lexical.Owned.External q policy oracle n args m x ok slots out z := by
  cases used with
  | native found leaf reply =>
    obtain ⟨b,hit,same,_⟩ := covers (chosen found)
    exact .native (by simp only [Machine.findProc,hit]) (same.symm.trans leaf) reply
  | worker found internal run =>
    obtain ⟨b,hit,same,⟨proof⟩⟩ := covers (chosen found)
    obtain ⟨r,other,equal⟩ := proof.run (chosen found) hit (by simpa using internal) run
    cases r <;> cases equal
    exact .worker (by simp only [Machine.findProc,hit]) (by rw [←same]; exact internal) other

def Agrees (p q : Checked) := ∀ (σ : Type) policy (oracle : Provider.Oracle σ),
  Lexical.Owned.External p policy oracle = Lexical.Owned.External q policy oracle

private theorem equivalent (forward : Covers p q) (backward : Covers q p) : Agrees p q := by
  intro σ policy oracle
  funext n args m host ok slots final z
  exact propext ⟨forward.transfer,backward.transfer⟩

private def cover (p q : Checked) (name : String) : Result (PLift (Covers p q)) :=
  match h : Alignment.certify p q name with
  | .ok _ => .ok ⟨allNames h⟩
  | .error why => .error why

def Coupled (p q : Checked) := Covers p q ∧ Covers q p

theorem Coupled.agrees (same : Coupled p q) : Agrees p q :=
  equivalent same.1 same.2

def align (left right : Checked) (name : String) : Result (PLift (Coupled left right)) := do
  let out ← cover left right name
  let back ← cover right left name
  return ⟨out.down,back.down⟩

def agree (left right : Checked) (name : String) : Result (PLift (Agrees left right)) :=
  (align left right name).map fun pair => ⟨pair.down.agrees⟩

end ViveProofs.Expressions.Resources
