-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Continued

/-! Resolve the shape of a slot declaration from its complete header.
    Logical slots use the same input and reader as a single-row header. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (structuredSlots structuredProc lineTokens)
open Vive.Source.Rows (Row nesting)
open Vive.Source.Headers (Context Scope Entry Head rawExit physicalSlots?)
open Header (bind_iff)

open Vive.Source in
/-- Publication records the issued header and procedure at the expanded row. -/
theorem physical_stages (read : (ctx : Context).physical s r words body = .ok t)
    (ordinary : RowHead.begins r.slice Bodies.ambientWords = false)
    (expands : ctx.sites.isEmpty = false) (localFile : ctx.exportedOnly = false) :
    Rows.Physical.readContract ctx.sites ctx.path r words = .ok () ∧
    ∃ pair, Vive.Source.Headers.physicalProcedure ctx.typeName? r ⟨r.number,visibleHeader words,ctx.file,1⟩ words = .ok pair ∧
      t.procedures = s.procedures.insert r.number pair := by
  simp only [Context.physical,ordinary,expands,localFile,Bool.false_or,Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure] at read
  obtain ⟨⟨⟩,checked,read⟩ := bind_iff.mp read
  obtain ⟨⟨header,proc⟩,raw,read⟩ := bind_iff.mp read
  obtain ⟨⟨n,c⟩,_,read⟩ := bind_iff.mp read
  cases read
  refine ⟨checked,(header,proc),raw,?_⟩
  simp only [Scope.annotateSlots]
  split <;> rfl

def RawExitAt (ts : Array Vive.Surface.Token) (i : Nat) :=
  ts[i]?.any (·.text == ")") ∧ ts[i+1]?.any (·.text == "ok") ∧ ts[i+2]?.any (·.text != "(")

theorem rawExit_iff (ts : Array Vive.Surface.Token) : rawExit ts ↔ ∃ i, i+2 < ts.size ∧ RawExitAt ts i := by
  have locate : ∀ n, rawExit.find ts n ↔ ∃ i, i < n ∧ RawExitAt ts i := by
    intro n; induction n with
    | zero => simp [rawExit.find]
    | succ n ih =>
      rw [rawExit.find,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,ih]
      simp only [show ∀ i : Nat, i < n+1 ↔ i = n ∨ i < n by omega,or_and_right,exists_or,exists_eq_left]
      simp only [RawExitAt,and_comm,and_left_comm,and_assoc]
  simp only [rawExit,locate,show ∀ i : Nat, (i < ts.size-2) ↔ i+2 < ts.size by omega]

private theorem mask (r : Row) (roles : Bool) (ts : Array Vive.Surface.Token) :
    physicalSlots? r roles ts =
      if roles && (!rawExit ts || structuredSlots (lineTokens (r.withTokens ts).slice)) then none
      else some (r.withTokens ts,lineTokens (r.withTokens ts).slice) := by
  cases roles <;> by_cases ok : rawExit ts <;> simp [physicalSlots?,ok]

def Slots (text : String) (ctx : Context) (r : Row) (s t : Scope) (e : Entry) :=
  if nesting r.slice 0 == 0 then
    if structuredProc r.slice then Logical ctx r s t e
    else ctx.physical s r (lineTokens r.slice) (Head.read r.slice).proc = .ok t ∧ e = .skip
  else
    ∃ ts, Spelling text ctx r ts ∧
      let row := r.withTokens ts
      let words := lineTokens row.slice
      if structuredProc r.slice && (!rawExit ts || structuredSlots words) then Logical ctx r s t e
      else ctx.physical s row words (Head.read r.slice).proc = .ok t ∧ e = .continued (ts.back!.line-r.number)

theorem slots_iff (auth : File.Authored text r) (ctx : Context) :
    ctx.slots s r (Head.read r.slice).proc = .ok (t,e) ↔ Slots text ctx r s t e := by
  have roles : structuredProc r.slice = ((Head.read r.slice).proc && structuredSlots (lineTokens r.slice)) := rfl
  unfold Context.slots Slots
  simp only [roles]
  split
  · split
    · exact logical_iff ..
    · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      simp [←and_assoc,exists_and_right,eq_comm]
  simp only [bind_iff,←spelling_iff auth]
  apply exists_congr; intro ts
  apply and_congr_right; intro read
  rw [mask]
  by_cases pick : structuredProc r.slice && (!rawExit ts || structuredSlots (lineTokens (r.withTokens ts).slice)) <;>
    rw [roles] at pick <;> simp only [pick,Bool.false_eq_true,↓reduceIte]
  · rw [←logical_iff]
    simp [Context.logical,Context.header,Context.tokens,read,bind,Except.bind,pure,Except.pure]
  · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    simp [←and_assoc,exists_and_right,eq_comm]

theorem Slots.entries (h : Slots text ctx r s t e) :
    (Vive.Source.Bodies.logicalHead r.slice ∧ Logical ctx r s t e) ∨ e = .skip ∨ ∃ n, e = .continued n := by
  have logical (x : structuredProc r.slice) : Vive.Source.Bodies.logicalHead r.slice := by
    unfold structuredProc at x
    simp [Vive.Source.Bodies.logicalHead,Head.logical,x]
  unfold Slots at h
  split at h
  · split at h
    · exact .inl ⟨logical (by assumption),h⟩
    · exact .inr (.inl h.2)
  obtain ⟨ts,_,h⟩ := h
  dsimp only at h
  split at h
  · rename_i both
    exact .inl ⟨logical (Bool.and_eq_true_iff.mp both).1,h⟩
  · exact .inr (.inr ⟨_,h.2⟩)

end ViveProofs.CoreSyntax.Headers
