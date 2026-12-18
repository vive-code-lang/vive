-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Replay.Revision
import ViveProofs.Packages.Loaded

/-! Inputs read from coalesced package images. A retained body
    supplies the executable frame. An object-only member supplies
    its signature, native ABI and refusal flag. -/
namespace ViveProofs.Packages.Replay.Archives
open Vive.Core Vive.Compiler.Package
open ViveProofs.Compiler.ByteLiterals (Pool relocate)

abbrev Archive := Vive.Compiler.Package.Unit

inductive Input where
  | body (value : Body)
  | provider (signature : Proc) (abi : LinkedWorker) (withoutRefusal : Bool)

def implementation (m : Member) := m.body.elim (Input.provider m.signature m.abi m.withoutRefusal) Input.body

def input (a : Archive) (name : String) := (a.members.find? (·.signature.name == name)).map implementation

structure Agreement (before after : Archive) (reads : List String) : Prop where
  records : before.records = after.records
  methods : before.methods = after.methods
  residents : before.residents = after.residents
  signatures : Loaded.signatures before = Loaded.signatures after
  literals : Loaded.literalPool before = Loaded.literalPool after
  reached : ∀ n ∈ reads, input before n = input after n

def restore (sigs : SSA.Signatures) (pool : Pool) (value : Input) :=
  relocate pool (match value with
    | .body b => b.open sigs
    | .provider signature abi refusal =>
      CheckedProc.ofCode {signature with nativeLeaf := some (.linked ⟨abi,refusal⟩)} #[] #[] #[] sigs)

theorem lookup (h : Loaded.Bundle units p img pool) (n : String) :
    p.findProc? n = (input img n).map (restore (Loaded.signatures img) pool) := by
  rw [h.find,←Loaded.lookup h.combined,input]
  cases img.members.find? (·.signature.name == n) with
  | none => rfl
  | some m =>
    simp only [Loaded.restored,Loaded.opened,implementation,Option.map]
    cases m.body <;> rfl

theorem merge {old new : Archive} (same : old.methods = new.methods) : mergeMethods [old] = mergeMethods [new] := by
  unfold mergeMethods
  simp only [List.forIn_cons,List.forIn_nil,same]
  rfl

theorem revision (before : link a = .ok p) (after : link b = .ok q)
    (left : coalesce a = .ok x) (right : coalesce b = .ok y) (agreement : Agreement x y reads) :
    Revision p q reads := by
  have l := Loaded.supplied before left
  have r := Loaded.supplied after right
  have calls := Except.ok.inj (l.methods.symm.trans ((merge agreement.methods).trans r.methods))
  apply Revision.of_lookup (link_unique before) (link_unique after)
  · simp only [context,l.records,r.records,agreement.records,calls,l.literals,r.literals,agreement.literals,
      l.residents,r.residents,agreement.residents,l.coEntries,r.coEntries]
  · intro n m
    rw [lookup l,lookup r,agreement.literals,agreement.signatures,agreement.reached n m]

/-- Re-coalescing the inputs suffices to link the next revision when
    their method table agrees. -/
theorem relink (before : link a = .ok p) (left : coalesce a = .ok x) (right : coalesce b = .ok y)
    (agreement : Agreement x y reads) : ∃ q, link b = .ok q ∧ Revision p q reads := by
  have binding := (merge agreement.methods).symm.trans (Loaded.supplied before left).methods
  have loaded : link b = .ok (ByteLiterals.intern (Loaded.image y p.methods)) := by
    obtain ⟨_,checked⟩ := Loaded.validated before left
    rw [Loaded.project right,binding,←agreement.records,checked]
    rfl
  exact ⟨_,loaded,revision before loaded left right agreement⟩

end ViveProofs.Packages.Replay.Archives
