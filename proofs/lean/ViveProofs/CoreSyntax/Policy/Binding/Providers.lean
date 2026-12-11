-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Redirect
import ViveProofs.Diagnostics.SourceRows.Origin

/-! In a program with parallel providers, each original worker
    remains in the inventory. A call at a join can refer to a
    new adapter while retaining its argument and grant cuts. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core Check
open Diagnostics.SourceRows (loop)

private def Rows (d : Proc) (ls : Array Line) :=
  ∀ (i : Nat) ln, d.body[i]? = some ln → ∃ r, ls[i]? = some r ∧ Rekey ln r

private theorem Rows.refl (d) : Rows d d.body := fun _ _ h => ⟨_,h,.same⟩

private theorem Rows.put (h : Rows d ls) (i : Nat) (key) : Rows d (ls.set! i (retargetWorker key d.body[i]!)) := by
  intro j ln at_
  obtain ⟨r,here,prior⟩ := h j ln at_
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  by_cases eq : i = j
  · subst j
    obtain ⟨idx,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    have valid := (Array.getElem?_eq_some_iff.mp here).1
    rw [if_pos rfl,if_pos valid,getElem!_pos d.body i idx]
    exact ⟨_,rfl,.changed⟩
  · rw [if_neg eq]
    exact ⟨r,here,prior⟩

private theorem Rows.stage (h : Rows d q.body) (hdr : profile q = profile d) : Stage Rekey d q := by
  refine ⟨hdr,fun ln mem _ => ?_⟩
  obtain ⟨i,at_⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨r,hit,rel⟩ := h i ln at_
  exact ⟨r,Array.mem_of_getElem? hit,rel⟩

private def Sent (a b : Proc) := Stage Rekey a b ∧ b.args = a.args

private def Found (d : Proc) (xs : Array Proc) := ∃ w ∈ xs, Sent d w

private theorem push (carry : src = d ∨ Found src prev) (new_ : Sent d out) : Found src (prev.push out) := by
  rcases carry with rfl | ⟨p,m,h⟩
  · exact ⟨out,Array.mem_push.mpr (.inr rfl),new_⟩
  · exact ⟨p,Array.mem_push.mpr (.inl m),h⟩

private abbrev Keys := Std.HashMap (String × String) String
private abbrev Rewrite := MProd (Array Line) (MProd Keys (Array Proc))
private abbrev Workers := MProd Keys (MProd (Array Proc) (Array Proc))

theorem provider_slots (ok : parallelProviders p hs = .ok out) (mem : src ∈ p.procs) :
    ∃ w ∈ out.procs, Stage Rekey src w ∧ w.args = src.args := by
  simp only [parallelProviders,pure_bind,Std.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact ⟨src,mem,(Rows.refl _).stage rfl,rfl⟩}
  split at ok <;> try {cases Except.ok.inj ok; exact ⟨src,mem,(Rows.refl _).stage rfl,rfl⟩}
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨names,edited,workers⟩,scan,ok⟩ := Result.bind_ok ok
  have found := visit (fun state : Workers => Found src state.2.1) scan mem (by
    rintro d ⟨keys,ds,ws⟩
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok
      exact fun h => push h ⟨(Rows.refl d).stage rfl,rfl⟩
    obtain ⟨⟨rows,newKeys,newWorkers⟩,read,ok⟩ := Result.bind_ok ok
    let P := fun x : Rewrite => Rows d x.1
    have mapped := loop P read (Rows.refl d) (by
      intro i _ x prior
      unfold Result.Ensures
      intro next step
      repeat' first
        | cases Except.ok.inj step; exact prior
        | split at step
      obtain ⟨_,calls,step⟩ := Result.bind_ok step
      cases Except.ok.inj step
      exact loop P calls prior (by
        rintro k _ ⟨body,keys,more⟩ old
        unfold Result.Ensures
        intro end_ one
        dsimp only at one
        repeat' first
          | (cases Except.ok.inj one; first | exact old | exact Rows.put old k _)
          | obtain ⟨_,_,one⟩ := Result.bind_ok one
          | simp only [pure_bind] at one
          | split at one))
    cases Except.ok.inj ok
    exact fun h => push h ⟨Rows.stage (q := {d with body := rows}) mapped rfl,rfl⟩)
  cases Except.ok.inj ok
  obtain ⟨w,member,same⟩ := found
  exact ⟨w,by simp [member],same⟩

theorem providers (ok : parallelProviders p hs = .ok out) (mem : src ∈ p.procs) :
    ∃ w ∈ out.procs, Stage Rekey src w := by
  obtain ⟨w,here,slot,_⟩ := provider_slots ok mem
  exact ⟨w,here,slot⟩

end ViveProofs.CoreSyntax.Policy.Binding
