-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Emission.Header
import ViveProofs.Inference.Package.Implementation.Table

/-! Publication fills a missing resident origin from the
    first loan at that position, using the source header's
    label for its parent. An explicit origin retains its token
    and source location after its parent has been checked. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open Publication
open ViveProofs.Effects.Package

def inherited (ps : Array ParamDecl) (loans : List ResidentInput) (i : Nat) :=
  (loans.find? (·.residentInput == i)).map (fun loan => ps[loan.parentInput]!.name)

def fill (parent : Option Token) (p : ParamDecl) := {p with origin := p.origin <|> parent}

private def update (original ps : Array ParamDecl) (loan : ResidentInput) :=
  ps.modify loan.residentInput (fill (some original[loan.parentInput]!.name))

private theorem fill_again (t : Token) (tail : Option Token) (p : ParamDecl) : fill tail (fill (some t) p) = fill (some t) p := by
  unfold fill
  cases p.origin <;> rfl

private theorem position (ls : List ResidentInput) (ps : Array ParamDecl) (i : Nat) :
    (ls.foldl (update orig) ps)[i]? = ps[i]?.map (fill (inherited orig ls i)) := by
  induction ls generalizing ps with
  | nil =>
    cases x : ps[i]? with
    | none => simp [x]
    | some p =>
      have id_ : fill none p = p := by cases p with | mk _ _ _ origin => cases origin <;> rfl
      simp [x,inherited,id_]
  | cons loan ls ih =>
    rw [List.foldl_cons,ih,update,Array.getElem?_modify]
    by_cases target : loan.residentInput = i
    · cases x : ps[i]? <;> simp [target,inherited,fill_again]
    · simp [target,inherited]

theorem origin_position (f : Member) (ls : Array ResidentInput) (i : Nat) :
    (loanOrigins f ls).params[i]? = f.params[i]?.map (fill (inherited f.params ls.toList i)) := by
  change (ls.foldl (update f.params) f.params)[i]? = _
  rw [←Array.foldl_toList]
  exact position ..

theorem authored_origin {i : Nat} (hit : f.params[i]? = some p) (explicit_ : p.origin = some origin) :
    (loanOrigins f ls).params[i]? = some p := by
  rw [origin_position,hit]
  cases p; cases explicit_; rfl

theorem loan_size (f : Member) (ls : Array ResidentInput) : (loanOrigins f ls).params.size = f.params.size := by
  have go (xs : List ResidentInput) (ps : Array ParamDecl) : (xs.foldl (update f.params) ps).size = ps.size := by
    induction xs generalizing ps with
    | nil => rfl
    | cons _ _ ih => simp [ih,update]
  change (ls.foldl (update f.params) f.params).size = _
  rw [←Array.foldl_toList]
  exact go ..

theorem loan_labels (f : Member) (ls : Array ResidentInput) : labels (loanOrigins f ls).params = labels f.params := by
  unfold labels
  apply Array.ext (by simp [loan_size])
  intro i l r
  have a : i < (loanOrigins f ls).params.size := by simpa using l
  have b : i < f.params.size := by simpa using r
  have eq := origin_position f ls i
  simp only [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b,Option.map_some,Option.some.injEq] at eq
  rw [Array.getElem_map,Array.getElem_map,Option.some.inj eq]; rfl

theorem advertised (f : Member) (pub : f.public) :
    Emission.advertised env m k f = loanOrigins f (loans env (key m k)) := by
  simp only [Emission.advertised,Emission.revision,pub,↓reduceIte,loans,Std.HashMap.getD_eq_getD_getElem?]
  cases env.residentInputs[memberName m.package m.name k]? <;> rfl

end ViveProofs.Inference.Package.Implementation.Transfer
