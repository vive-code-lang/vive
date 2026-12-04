-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Turn
import ViveProofs.Diagnostics.Ordered

/-! Package dependencies are gathered by their exact registered identities, in request order. A refusal identifies the first missing or previously rejected image. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

def absent (id : String) := "missing package " ++ id

def Failure (tab : Table) (id e : String) :=
  (tab[id]? = none ∧ e = absent id) ∨ tab[id]? = some (.error e)

theorem dependency_error {id : String} : dependency tab id = .error msg ↔ Failure tab id msg := by
  unfold dependency Failure
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases tab[id]? <;> simp [absent,eq_comm]

theorem supplied {tab : Table} {id : String} : dependency tab id = .ok img ↔ tab[id]? = some (.ok img) := by
  unfold dependency
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases tab[id]? <;> simp

def Available (tab : Table) (needs : List String) (got : List PackageImage) :=
  needs.map (fun id => tab[id]?) = got.map (fun img => some (.ok img))

private theorem admits (needs : List String) : needs.mapM (dependency tab) = .ok deps ↔ Available tab needs deps := by
  induction needs generalizing deps with
  | nil => cases deps <;> simp [Available,pure,Except.pure]
  | cons id needs ih =>
    rw [List.mapM_cons]
    constructor
    · intro ok
      obtain ⟨img,read,ok⟩ := Vive.Core.Result.bind_ok ok
      obtain ⟨_,rest,ok⟩ := Vive.Core.Result.bind_ok ok
      cases ok
      change tab[id]? :: _ = some (.ok img) :: _
      rw [supplied.mp read]; exact congrArg _ (ih.mp rest)
    · intro match_
      cases deps with
      | nil => cases match_
      | cons img xs =>
        obtain ⟨first,last⟩ := List.cons.inj match_
        rw [supplied.mpr first,ih.mpr last]
        rfl

theorem gather_ok : gather tab spec = .ok deps ↔ Available tab spec.dependencies deps := admits spec.dependencies

structure Blocker (tab : Table) (spec : PackageInput) (i : Nat) (key msg : String) : Prop where
  failure : FirstError (dependency tab) spec.dependencies i msg
  name_ : spec.dependencies[i]? = some key
  cause : Failure tab key msg

theorem Blocker.prior (b : Blocker tab spec i key msg) (j_ : j < i) :
    ∃ dep img, spec.dependencies[j]? = some dep ∧ tab[dep]? = some (.ok img) := by
  obtain ⟨k,v,hit,ok⟩ := b.failure.prior j_
  exact ⟨k,v,hit,supplied.mp ok⟩

theorem Blocker.unique (a : Blocker tab spec i key e) (b : Blocker tab spec j alt msg) :
    i = j ∧ key = alt ∧ e = msg := by
  obtain ⟨rfl,rfl⟩ := a.failure.unique b.failure
  exact ⟨rfl,Option.some.inj (a.name_.symm.trans b.name_),rfl⟩

theorem gather_error : gather tab spec = .error msg ↔ ∃ i key, Blocker tab spec i key msg := by
  change spec.dependencies.mapM (dependency tab) = .error msg ↔ _
  rw [list_error_iff]
  constructor
  · rintro ⟨i,err⟩
    obtain ⟨key,hit,why⟩ := err.item
    exact ⟨i,key,err,hit,dependency_error.mp why⟩
  · rintro ⟨i,_,b⟩
    exact ⟨i,b.failure⟩

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
