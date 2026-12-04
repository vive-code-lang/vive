-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Capture
import ViveProofs.Renderer.Views.Mapping.Words

/-! A return from the scalar helper replaces exactly those private
    words passed by address. Both are defined on return even if the
    helper refuses the element. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open ByteCopy (Locals cells)
variable {s child : Slots} {n : Nat} {t : Locals} {x : UInt64} {cap : Option UInt64}

theorem seen (h : readWord s i = some x) : s[i]? = some (atom x) := by
  unfold readWord at h
  split at h <;> cases h; assumption

private theorem pass {r : Bool} (h : readWord s i = some x) :
    Call.Route.pass vars s m ⟨i,r,none⟩ = some (atom x) := by
  cases r <;> simp [Call.Route.pass,Call.actual,seen h,atom,ByteCopy.atom]

theorem send (space : n+6 < s.size) (room : cap.isSome → n+8 < s.size) (h : t.sample = atom x) :
    Call.gather vars (cells n s (prepare t cap)) m (routes n lhs rhs cap.isSome) = some (arguments x cap) := by
  let u := prepare t cap
  have a₁ := pass (r:=lhs) (vars:=vars) (m:=m) (ByteCopy.sample space u (b:=x) h)
  unfold u at a₁
  cases cap with
  | none => simp [Call.gather,routes,arguments,a₁,atom,ByteCopy.atom]
  | some y =>
    have a₂ := pass (r:=rhs) (vars:=vars) (m:=m) (ByteCopy.captured (room rfl) (prepare t (some y)) (b:=y) rfl)
    simp [Call.gather,routes,arguments,a₁,a₂,atom,ByteCopy.atom]

private theorem patch {write : Bool} (seen : readWord child i = some v) :
    (if write then child[i]! else atom x) = atom (returned write child i x) := by
  cases write <;> simp [returned,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Mapping.seen seen,seen]

private theorem restoreAt (v : Slots) (live : i < v.size) :
    (Call.restore v child (routes n lhs rhs cap_))[i]'(by simp [Call.restore,live]) =
      if i=n+5 ∧ lhs then child[0]! else if i=n+8 ∧ cap_ ∧ rhs then child[1]! else v[i] := by
  have first : ((n+5 == i) && lhs) = decide (i=n+5 ∧ lhs) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,eq_comm (a:=n+5) (b:=i)]
  have second : ((n+8 == i) && rhs) = decide (i=n+8 ∧ rhs) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,eq_comm (a:=n+8) (b:=i)]
  cases cap_
  all_goals simp only [Call.restore,Array.getElem_ofFn,routes,Bool.false_eq_true,if_false,if_true,List.zipIdx_cons,List.zipIdx_nil,
    List.find?,first,second,and_false,false_and,true_and]
  all_goals by_cases a : i=n+5 ∧ lhs <;> by_cases b : i=n+8 ∧ rhs <;> simp [a,b]

theorem restore {k : Kernel find} (h : t.sample = atom x) (result : (k.invoke x cap).result = some (ok,child)) :
    Call.restore (cells n s (prepare t cap)) child (routes n lhs rhs cap.isSome) =
      cells n s (receive t (exchange lhs rhs x cap (ok,child))) := by
  apply Array.ext (by simp [Call.restore])
  intro i _ hi
  have valid : i < (cells n s (prepare t cap)).size := by simp at hi ⊢; assumption
  rw [restoreAt _ valid]
  by_cases one : i=n+5
  · subst i
    obtain ⟨v,has⟩ := first result
    simpa [cells,Locals.at,prepare,receive,exchange,h] using patch (write:=lhs) (x:=x) has
  by_cases two : i=n+8
  · subst i
    cases cap with
    | none => simp [cells,Locals.at,prepare,receive,exchange]
    | some y =>
      obtain ⟨v,has⟩ := second result
      simpa [cells,Locals.at,prepare,receive,exchange] using patch (write:=rhs) (x:=y) has
  · simp [cells,Locals.at,prepare,receive,one,two]

end ViveProofs.Renderer.Views.Mapping
