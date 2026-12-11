-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope
import Vive.Core.Check.Resolve.Generated
import Vive.Core.IR.Object.Proof

/-! Only an owned buffer or inline aggregate can lend an exclusive view.
    A slice lends a shared typed view of all its visible elements. -/
namespace ViveProofs.CoreSyntax.StorageOp.Generated
open Vive.Core
open Check (OperandScope)
open Header (bind_iff)

def Permitted (records : List Record) (actual formal elem : Ty) (shape : Option ObjectShape) :=
  (actual.isLoan = false ∨ formal.isExclusiveView = false) ∧
    (formal = Ty.view true elem ∨ formal = Ty.view false elem ∨ elem = Ty.octet ∧ formal.isByteView) ∧
    ∃ repr, ObjectShape.ofType records elem = .ok repr ∧ repr.plain ∧
      (if elem.isScalar then none else some repr) = shape

def ElementLoan (records : List Record) (actual formal : Ty) (extent : LoanExtent) (elem : Ty) :=
  match extent with
  | .fixed n shape => actual.referent = Ty.array n elem ∧ Permitted records actual formal elem shape
  | .place shape => actual.referent = elem ∧ (elem matches .named .. | .array ..) ∧
      ObjectShape.ofType records elem = Except.ok shape ∧ shape.plain ∧
      (actual.isLoan = false ∨ formal.isExclusiveView = false) ∧
      (formal = Ty.view true elem ∨ formal = Ty.view false elem)
  | .buffer shape => actual = Ty.buf elem ∧ ObjectShape.ofType records elem = Except.ok shape ∧
      shape.plain ∧ (formal = Ty.view true elem ∨ formal = Ty.view false elem)
  | .slice => actual = Ty.slice elem ∧ formal = Ty.view false elem ∧ (ObjectShape.scalar elem).bytePlain

private theorem permission (e : actual.referent = Ty.array n t) :
    actual.elementLoan? formal records = some (.fixed n shape,t) ↔ Permitted records actual formal t shape := by
  by_cases same : actual.wholeView formal
  · have mode := ((Ty.wholeView_iff ..).mp same).2
    rw [e] at mode
    simp [Ty.elementLoan?,same,guard,Option.bind_eq_some]
    have ne : Ty.array n t ≠ t := by
      intro eq
      have := congrArg sizeOf eq
      simp at this
    rcases mode with rfl | rfl <;> simp [Permitted,ne,Ty.isByteView]
  simp [Ty.elementLoan?,same,e,Permitted,guard,Option.bind_eq_some,or_assoc]
  cases ObjectShape.ofType records t <;> simp [Except.toOption]
  cases actual.isLoan <;> by_cases l : formal = Ty.view true t <;> by_cases r : formal = Ty.view false t <;> simp [l,r]

theorem element_iff : actual.elementLoan? formal records = some (extent,t) ↔ ElementLoan records actual formal extent t := by
  cases extent with
  | fixed n shape =>
    constructor
    · intro ok
      have e : actual.referent = Ty.array n t := (Ty.elementLoan_spec ok).1
      exact ⟨e,(permission e).mp ok⟩
    · rintro ⟨e,p⟩; exact (permission e).mpr p
  | place shape =>
    constructor
    · intro ok
      obtain ⟨eq,desc,mode,access⟩ := Ty.elementLoan_place ok
      obtain ⟨inline_,ty⟩ := (Ty.wholeView_iff ..).mp mode
      rw [eq] at inline_ ty
      refine ⟨eq,inline_,desc,(Ty.elementLoan_spec ok).2.2,?_,ty⟩
      cases h : formal.isExclusiveView
      · exact Or.inr rfl
      · exact Or.inl (by simpa using access h)
    · rintro ⟨eq,inline_,desc,plain,access,ty⟩
      have mode := (Ty.wholeView_iff actual formal).mpr (by rw [eq]; exact ⟨inline_,ty⟩)
      simp [Ty.elementLoan?,mode,guard,eq,desc,Except.toOption,plain,access]
  | buffer shape =>
    by_cases h : actual = Ty.buf t ∧ ObjectShape.ofType records t = Except.ok shape
    · simp [ElementLoan,h.1,h.2,Ty.elementLoan?,Ty.wholeView_iff,Ty.referent,guard,Option.bind_eq_some]
      by_cases yes : formal = .view true t <;> simp [yes, and_comm, Except.toOption]
    · exact ⟨fun ok => (h (Ty.elementLoan_buffer ok)).elim,fun loan => (h ⟨loan.1,loan.2.1⟩).elim⟩
  | slice =>
    by_cases h : actual = Ty.slice t
    · simp [ElementLoan,h,Ty.elementLoan?,Ty.wholeView_iff,Ty.referent,guard,Option.bind_eq_some]
    · exact ⟨fun ok => (h (Ty.elementLoan_slice ok)).elim,fun loan => (h loan.1).elim⟩

/-- A shared projection retains the existing octets of the sequence. -/
def shared (actual formal : Ty) : Bool :=
  (formal == .bytes || formal == .view false .octet) &&
    (actual matches .slice .octet | .ref (.buf .octet) | .ref (.array _ .octet) | .buf .octet | .array _ .octet)

theorem shared_eq : shared actual formal = actual.sharesOctets formal := rfl

def grant (src dst : Nat) (actual formal : Ty) (materialized : Op) : Op :=
  if shared actual formal then .host (.shareBytes dst src) else materialized

theorem grant_eq : grant src dst actual formal op =
    if actual.sharesOctets formal then .host (.shareBytes dst src) else op := rfl

def emit (lend : Bool) (root dst : Nat) (n : LoanExtent) (t formal : Ty) : Op :=
  .object (if lend then .lend dst root n t else .restore root dst n t formal.isExclusiveView)

def Projection (records : List Record) (lend : Bool) (src dst : Nat) (actual ty : Ty) (op : Op) :=
  if lend && shared actual ty then .host (.shareBytes dst src) = op
  else ∃ n t, ElementLoan records actual ty n t ∧ emit lend src dst n t ty = op

def Transfer (records : List Record) (s : OperandScope) (lend : Bool) (view src : String) (op : Op) :=
  ∃ j i, SystemOp.Place s src j ∧ SystemOp.Place s view i ∧
    Projection records lend j i (s.slot j).ty (s.slot i).ty op

private theorem projection_iff (actual ty : Ty) (lend : Bool) :
    (do
      if lend && actual.sharesOctets ty then return .host (.shareBytes dst src)
      let some (count,elem) := actual.elementLoan? ty records | throw "incompatible element loan"
      return emit lend src dst count elem ty : Result Op) = .ok op ↔ Projection records lend src dst actual ty op := by
  unfold Projection
  rw [shared_eq]
  by_cases share : (lend && actual.sharesOctets ty) = true
  · simp only [if_pos share,pure,Except.pure,Except.ok.injEq]
  · simp only [if_neg share]
    constructor
    · intro ok
      split at ok <;> try contradiction
      rename_i n t loan
      exact ⟨n,t,element_iff.mp loan,Except.ok.inj ok⟩
    · rintro ⟨n,t,h,rfl⟩
      rw [element_iff.mpr h]
      rfl

theorem transfer_iff (s : OperandScope) (lend : Bool) (view src : String) :
    (do
      let root ← s.index src
      let dst ← s.index view
      let ty := (s.slot dst).ty
      if lend && (s.slot root).ty.sharesOctets ty then return .host (.shareBytes dst root)
      let some (count,elem) := (s.slot root).ty.elementLoan? ty records | throw "incompatible element loan"
      return emit lend root dst count elem ty : Result Op) = .ok op ↔ Transfer records s lend view src op := by
  simp only [Transfer,bind_iff,SystemOp.Place,projection_iff,exists_and_left]

end ViveProofs.CoreSyntax.StorageOp.Generated
