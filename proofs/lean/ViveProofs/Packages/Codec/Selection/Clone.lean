-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Reads
import ViveProofs.Diagnostics.Clone.Stream

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

theorem scope (d : Proc) : ValueInputs.bodyScope (procedure d) = procedure (ValueInputs.bodyScope d) := by
  simp only [procedure,ValueInputs.bodyScope,Id.run,bind,pure,Id.instMonad]
  split <;> rfl

private theorem concurrent (p : Checked) (xs) :
    KeyLower.concurrent (graph p) xs = KeyLower.concurrent p xs := by
  unfold KeyLower.concurrent
  congr 1
  funext x
  simp only [pick]
  cases p.procedure x.1.name <;> rfl

theorem clock (mode : ImageLayout) : mode.clock (graph p) named = mode.clock p named := by
  cases mode
  · exact concurrent p named
  · rfl

private theorem reify (p : Checked) (d : Proc) (ln : Line) :
    reifyInstruction (graph p) named key (procedure d) bindings locals (text ln) i more timed =
    reifyInstruction p named key d bindings locals ln i more timed := by
  simp only [reifyInstruction,method,← Check.indexedSlot]
  rfl

private theorem row (d : Proc) (pc : Nat) : (procedure d).body[pc]! = text d.body[pc]! := by
  simp only [procedure,getElem!_def,Array.getElem?_map]
  cases d.body[pc]? <;> rfl

variable {d : Proc} {f g : Diagnostics.Clone.Emit}
theorem visit (same : ∀ xs line i rest, g xs (text line) i rest = f xs line i rest)
    (pending : List (Instr×Nat)) (locals : List Slot) (labels : List (String×Nat)) (rows : Array Line) :
    clone.visit (procedure d) bs g pending locals labels rows = clone.visit d bs f pending locals labels rows := by
  induction pending generalizing locals labels rows with
  | nil => rfl
  | cons at_ more ih =>
    obtain ⟨i,pc⟩ := at_
    rw [clone.visit,clone.visit]
    simp only [row,same,ih]
    rfl

/-- Only byte-map templates are carried into the rechecker with an
    existing non-native body. Its canonical loop is regenerated there. -/
def template (d : Proc) : Proc :=
  if d.nativeLeaf.isSome then d
  else if d.byteMap.isSome && !d.floatFamily then procedure d else d

def Printed (d : Proc) := d.body.map text = d.body

/-- A native declaration or a deferred floating family with a map
    keeps its source body through both cloning and template expansion. -/
def KeepsBody (d : Proc) := d.nativeLeaf.isSome ∨ d.byteMap.isSome ∧ d.floatFamily
def HeaderForm (d : Proc) := KeepsBody d → Printed d

def Headers (p : Checked) := ∀ name q, p.procedure name = .ok q → HeaderForm q.decl

theorem Printed.exact (h : Printed d) : procedure d = d := by
  unfold Printed at h
  unfold procedure; rw [h]

private theorem ok_bind (f : α → Result β) : (Except.ok x >>= f) = f x := rfl
private theorem pure_map (f : α → β) : (pure x : Result α).map f = .ok (f x) := rfl

theorem cloned (tokens : Headers p) (inst : ProcInstance) :
    clone (graph p) named spare inst symbol key timed = (clone p named spare inst symbol key timed).map template := by
  unfold clone
  simp only [pick,then_map,method]
  cases hit : p.procedure inst.name with
  | error e => rfl
  | ok q =>
    have ident : (worker q).decl = procedure q.decl := rfl
    have visible : (worker q).decl.nativeLeaf = q.decl.nativeLeaf := rfl
    have shape : (worker q).decl.byteMap = q.decl.byteMap := rfl
    simp only [ok_bind,visible,shape]
    by_cases ext : q.decl.nativeLeaf.isSome
    · simp only [ext,↓reduceIte,ident,(tokens _ _ hit (.inl ext)).exact,map_then,pure_map,template]
      rfl
    · simp only [if_neg ext,pure_bind]
      cases at_ : q.decl.byteMap with
      | some spec =>
        have has : q.decl.byteMap.isSome := by rw [at_];rfl
        by_cases family : q.decl.floatFamily
        · simp [ident,(tokens _ _ hit (.inr ⟨has,family⟩)).exact,template,family,ext,pure_map,at_] <;> rfl
        · simp [ident,template,ext,family,procedure,pure_map,at_] <;> rfl
      | none =>
        have loop (bindings) := visit (d:=q.decl) (bs:=bindings)
          (f:=reifyInstruction p named key (ValueInputs.bodyScope q.decl) bindings (clock := timed))
          (g:=reifyInstruction (graph p) named key (procedure (ValueInputs.bodyScope q.decl)) bindings (clock := timed))
          (fun xs ln i more => reify p _ ln)
        simp only [reach,ident,scope,loop,map_then]
        simp [template,ext,at_,procedure,pure_map] <;> rfl

end ViveProofs.Packages.Codec.Select
