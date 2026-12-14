-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Model

/-! Resizing accounts for four held words per slot. Denial restores the
    held count. Attempt and release histories remain in the exact outcome. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

theorem paid (x : Input K) : x.directory.held=x.mem.held+(if (Alloc.directory x.job).1 then words x.cap else 0) := by
  have key : (Alloc.directory x.job).2.held=x.mem.held+(if (Alloc.directory x.job).1 then words x.cap else 0) :=
    Alloc.charged ..
  unfold Input.directory Alloc.after
  split <;> simp_all [Alloc.stamped]

private theorem freed (d : Directory) (m : Memory) : (Reference.release d.owner m).held=m.held-words d.cap := by
  simp [Directory.owner,release]
theorem held (x : Input K) :
    x.result.mem.held=if x.result.ok then x.mem.held+4*x.cap-4*x.t.cap else x.mem.held := by
  have a := paid x
  have b : x.grow.2.held=x.directory.held+(if x.grow.1 then x.cap-x.t.cap else 0) := Alloc.charged ..
  have c : (Alloc.final x.job).held=x.mem.held+(if Alloc.ok x.job then 4*x.cap else 0) := Alloc.held _
  have eq : x.dir.cap=x.cap := rfl
  have orig : x.t.dir.cap=x.t.cap := rfl
  have f := facts x
  unfold Input.result
  cases t : x.status <;> rw [t] at f
  case keep =>
    simp only [Input.outcome,↓reduceIte]; have := f.same.mp rfl; omega
  case dir =>
    have e : (Alloc.directory x.job).1=false := f.first rfl
    simp [Input.outcome,a,e]
  case row =>
    have first : (Alloc.directory x.job).1=true := f.first rfl
    have deny : x.grow.1=false := f.second rfl
    simp [Input.outcome,freed,eq,a,b,first,deny]
  case alloc =>
    have deny : Alloc.ok x.job=false := f.sparse (by intro no; cases no) rfl
    simp [Input.outcome,c,deny]
  case move d =>
    cases d
    · have grant : Alloc.ok x.job=true := f.sparse (by intro no; cases no) rfl
      simp only [Input.outcome,Input.release,freed,Input.staged,Mode.dense,Bool.false_eq_true,↓reduceIte,Alloc.charge,c,grant,orig,words,dirs]
      omega
    · have le : x.t.cap<x.cap := of_decide_eq_true f.grows
      have first : (Alloc.directory x.job).1=true := f.first rfl
      have grant : x.grow.1=true := f.second rfl
      simp only [Input.outcome,Input.release,freed,Input.staged,Mode.dense,↓reduceIte,b,a,first,grant,orig,words,dirs]
      omega

end Vive.Core.Reference.Library.WordSet.Rehash
