-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Formals

/-! The caller supplies the live arguments in formal order. The
    declaration determines the capability of each view. The runtime
    descriptor supplies its storage medium. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core
namespace Borrowed

inductive Carrier where
  | word
  | view (medium : Medium)
  | foreign
  deriving DecidableEq

def Carrier.read : Ty → Carrier
  | .word => .word
  | .bytes | .mutbytes | .packedBytes .. => .view .bytes
  | .span => .view .words
  | _ => .foreign

def Actual.carrier : Actual → Carrier
  | .word _ => .word
  | .view d => .view d.medium

def Formal.type : Formal → Ty
  | .word => .word
  | .view _ .words => .span
  | .view _ .bytes => .bytes
  | .view _ .mutableBytes => .mutbytes

def Formal.carrier := Carrier.read ∘ Formal.type

@[simp] theorem Formal.word_type : Formal.word.carrier = .word := rfl
@[simp] theorem Formal.view_type : (Formal.view n k).carrier = .view (.ofView k) := by cases k <;> rfl

def inputTypes (q : CheckedProc) := (q.decl.args.filter (·.live)).map (·.ty)

def aligned (q : CheckedProc) (xs : Actuals) := (inputTypes q).map Carrier.read = xs.map Actual.carrier

def fits (fs : Formals) (q : CheckedProc) := fs.names.Nodup ∧ fs.map Formal.type = inputTypes q
instance : Decidable (fits fs q) := by unfold fits; infer_instance

theorem Formals.accepts (fs : Formals) (xs : Actuals) : (fs.read xs).isSome ↔
    fs.names.Nodup ∧ fs.map Formal.carrier = xs.map Actual.carrier := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp [read,names]
  | cons f fs ih =>
    cases xs with
    | nil => cases f <;> simp [read,names]
    | cons value xs =>
      cases f <;> cases value <;> simp [read,names,Actual.carrier,ih]
      rename_i n k v
      split <;> simp_all
      rename_i h; intro fresh _ eq; exact (fresh (h eq.symm)).elim

theorem fits.aligned (h : fits fs q) : (fs.read xs).isSome ↔ aligned q xs := by
  rw [Formals.accepts,Borrowed.aligned,←h.2]
  simp [h.1,Formal.carrier]

end Borrowed

end Vive.Compiler.Correspondence.Lexical
