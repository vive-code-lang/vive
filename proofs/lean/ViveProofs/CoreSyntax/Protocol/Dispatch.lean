-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Qualified
import ViveProofs.CoreSyntax.StorageOp.Direct

/-! Qualified operations of the three standard libraries select
    their protocol reader in the actual Core decoder. Integer,
    lane and float dispatch occupy disjoint name prefixes. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Core
open Vive.Std (Library)
open Vive.Std.Primitives (lower)

theorem namespace_ (lib : Library) (tail : String) : ((qualified lib tail).splitOn ".").head! = lib.name := by
  have plain : ∀ c ∈ lib.name.toList, c != '.' := fun c mem => bne_iff_ne.mpr (fun eq => lib_plain lib (eq ▸ mem))
  rw [show ((qualified lib tail).splitOn ".").head! = _ from Text.splitOn_head _ '.']
  have eq : (qualified lib tail).toList = lib.name.toList ++ '.'::tail.toList := by simp [qualified]
  rw [eq,List.takeWhile_append_of_pos plain]
  simp

theorem reader (lib : Library) (verb : String) (args : List String) (p : Program) (s : Check.OperandScope) :
    Check.resolveOp p s (qualified lib verb::args) =
      (do let op ← lower s.decl.imports (s.decl.slots.map (·.name)) (qualified lib verb::args); return Op.protocol op) := by
  have dot : (qualified lib verb).contains '.' := by rw [Text.contains_iff]; simp [qualified]
  have found : Library.resolve lib.name = .ok lib := library_iff.mpr rfl
  have root : StorageOp.root (qualified lib verb) = lib.name := by rw [←StorageOp.root_iff,namespace_]
  have outside : Vive.Source.StorageOp.group? (qualified lib verb) = none := by
    cases hit : Vive.Source.StorageOp.group? (qualified lib verb)
    · rfl
    have bad := (StorageOp.catalogName hit).2.2.2.1
    rw [root,found] at bad
    contradiction
  have different : lib.name ≠ "fp" := by cases lib <;> decide
  have fp : (qualified lib verb).startsWith "fp." = false :=
    Bool.eq_false_iff.mpr fun yes => different (root.symm.trans (StorageOp.float_root yes))
  cases args <;> simp [Check.resolveOp,outside,fp,namespace_,dot,found,Except.isOk,Except.toBool]

theorem resolve_iff (lib : Library) : Check.resolveOp p s (qualified lib verb::args) = .ok out ↔
    ∃ op, Command (s.decl.slots.map (·.name)) (qualified lib verb::args) op ∧ op.library ∈ s.decl.imports ∧
      out = Op.protocol op := by
  rw [reader,Header.bind_iff]
  simp only [lower_iff,pure,Except.pure,Except.ok.injEq]
  simp only [and_assoc,eq_comm]

theorem admitted {s : Check.OperandScope} (original : Primitive (s.decl.slots.map (·.name)) lib (verb::args) op) :
    Check.resolveOp p s (qualified lib verb::args) = .ok (.protocol op) ↔ lib ∈ s.decl.imports := by
  rw [resolve_iff]
  constructor
  · rintro ⟨_,_,imp,eq⟩
    cases eq
    rwa [original.library] at imp
  · intro h
    exact ⟨op,⟨lib,verb,args,rfl,original⟩,by rwa [original.library],rfl⟩

end ViveProofs.CoreSyntax.Protocol
