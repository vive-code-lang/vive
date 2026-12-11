-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Writes
import Vive.Compiler.Correspondence.Lexical.Borrowed.Permissions
import Vive.Core.Reference.Operations

/-! The readable and writable byte positions of a call are determined
    by its declared formals and corresponding actual arguments.
    Window projection and delegation stay inside those positions. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed
namespace Writes

def view : Borrow → Area
  | .bytes v => fun r i => v.region = r ∧ v.start ≤ i ∧ i < v.start+v.length
  | .words _ => fun _ _ => False

def footprint (mode : Bool) : Formals → Actuals → Area
  | .view _ k::fs,.view v::xs => fun r i => (grants k mode ∧ view v r i) ∨ footprint mode fs xs r i
  | .word::fs,.word _::xs => footprint mode fs xs
  | _,_ => fun _ _ => False

def visible (mode : Bool) (fs : Formals) (ctx : Roots) : Area :=
  fun r i => ∃ n d, ctx n = some d ∧ fs.permits n mode ∧ view d r i

private theorem located (h : Given env fs xs words) (name : Formal.view n k ∈ fs)
    (known : env n = some d) (permit : grants k mode) : inside (view d) (footprint mode fs xs) := by
  induction h with
  | nil => cases name
  | word _ ih => exact ih (by simpa using name)
  | view seen _ _ ih =>
    rcases List.mem_cons.mp name with eq|mem
    · cases eq
      cases Option.some.inj (known.symm.trans seen)
      exact fun _ _ loc => .inl ⟨permit,loc⟩
    · exact fun r i loc => .inr (ih mem r i loc)

theorem supplied (h : Given ctx fs xs ws) : inside (visible mode fs ctx) (footprint mode fs xs) := by
  rintro r i ⟨n,d,known,perm,loc⟩
  obtain ⟨_,hit,can⟩ := Formals.permits_iff.mp perm
  exact located h hit known can r i loc

theorem subview {start count : Nat} {d : Borrow} (sub : d.slice start count = some v) : inside (view v) (view d) := by
  cases d with
  | words p =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp sub
    exact fun _ _ h => h
  | bytes p =>
    obtain ⟨_,hit,rfl⟩ := Option.map_eq_some'.mp sub
    obtain ⟨reg,lower,upper⟩ := ByteView.window_within hit
    simp only [inside,view,reg]
    rintro r i ⟨eq,lo,hi⟩
    exact ⟨eq,by omega,by omega⟩

private theorem borrowed {l : Loan} (h : l.take env ws = some (d,tail)) :
    ∃ p, env l.name = some p ∧ inside (view d) (view p) := by
  cases known : env l.name with
  | none => simp [Loan.take,known] at h
  | some p =>
    cases sel : l.window with
    | false =>
      simp [Loan.take,known,sel] at h
      obtain ⟨rfl,_⟩ := h
      exact ⟨_,rfl,fun _ _ h => h⟩
    | true =>
      rcases ws with _|⟨lo,_|⟨hi,vs⟩⟩ <;> simp only [Loan.take,known,sel,↓reduceIte,bind,Option.bind] at h
      · cases h
      · cases h
      by_cases ord : lo.toNat > hi.toNat
      · simp [ord] at h
      rw [if_neg ord] at h
      cases cut : p.slice lo.toNat (hi.toNat-lo.toNat) <;> simp [cut] at h
      obtain ⟨rfl,_⟩ := h
      exact ⟨p,rfl,subview cut⟩

theorem delegated {ps fs : Formals} (permit : ps.lends fs ls) (inputs : fs.supply env ls ws = some xs) :
    inside (footprint mode fs xs) (visible mode ps env) := by
  induction fs generalizing xs ls ws with
  | nil => exact fun _ _ h => by cases xs <;> cases h
  | cons f fs ih =>
    cases f with
    | word =>
      cases ws with
      | nil => cases ls <;> cases inputs
      | cons w tail =>
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some'.mp inputs
        exact ih permit h
    | view n k =>
      cases ls with
      | nil => cases permit
      | cons l rest =>
        obtain ⟨authority,all⟩ := Bool.and_eq_true_iff.mp permit
        cases t : l.take env ws with
        | none => simp [Formals.supply,t] at inputs
        | some pair =>
          obtain ⟨d,vs⟩ := pair
          obtain ⟨p,loc,part⟩ := borrowed t
          simp only [Formals.supply,t,bind,Option.bind] at inputs
          split at inputs <;> try contradiction
          cases seen : Formals.supply env fs rest vs with
          | none => simp [seen] at inputs
          | some ys =>
            simp [seen] at inputs
            cases inputs
            intro r i ok
            rcases ok with ⟨access,in_⟩|later
            · exact ⟨l.name,p,loc,Formals.delegate authority access,part r i in_⟩
            · exact ih all seen r i later

end Writes
end Borrowed

end Vive.Compiler.Correspondence.Lexical
