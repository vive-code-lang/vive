-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope
import Vive.Core.Check.Resolve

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
def grant (src dst : Nat) (actual formal : Ty) (materialized : Op) : Op :=
  if (formal = .bytes ∨ formal = .view false .octet) ∧
      (actual matches .slice .octet | .ref (.buf .octet) | .ref (.array _ .octet) | .buf .octet | .array _ .octet) then
    .host (.shareBytes dst src)
  else materialized

theorem grant_eq : grant src dst actual formal op =
    if actual.sharesOctets formal then .host (.shareBytes dst src) else op := by
  simp only [grant,Ty.sharesOctets,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  rfl

def emit (lend : Bool) (root dst : Nat) (n : LoanExtent) (t actual formal : Ty) : Op :=
  if lend then grant root dst actual formal (.object (.lend dst root n t))
  else .object (.restore root dst n t formal.isExclusiveView)

def Transfer (records : List Record) (s : OperandScope) (lend : Bool) (view src : String) (op : Op) :=
  ∃ j i n t, SystemOp.Place s src j ∧ SystemOp.Place s view i ∧
    ElementLoan records (s.slot j).ty (s.slot i).ty n t ∧ emit lend j i n t (s.slot j).ty (s.slot i).ty = op

theorem transfer_iff (s : OperandScope) (lend : Bool) (view src : String) :
    (do
      let root ← s.index src
      let dst ← s.index view
      let ty := (s.slot dst).ty
      let some (count,elem) := (s.slot root).ty.elementLoan? ty records | throw "incompatible element loan"
      return emit lend root dst count elem (s.slot root).ty ty) = .ok op ↔ Transfer records s lend view src op := by
  constructor
  · intro ok
    obtain ⟨j,r,h⟩ := bind_iff.mp ok
    obtain ⟨i,d,h⟩ := bind_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i n t loan
    exact ⟨j,i,n,t,r,d,element_iff.mp loan,Except.ok.inj h⟩
  · rintro ⟨j,i,n,t,r,d,loan,rfl⟩
    refine bind_iff.mpr ⟨j,r,bind_iff.mpr ⟨i,d,?_⟩⟩
    dsimp only; rw [element_iff.mpr loan]; rfl

end ViveProofs.CoreSyntax.StorageOp.Generated
