-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import Vive.Core.Typing.Monotone

/-! An outgoing window whose immediate parent is being retired inherits
    that parent’s sole surviving lender. The source traversal and the
    declarative rule agree, including duplicate paths to that lender. -/
namespace Vive.Core.Check.Flow.Retirement

variable {f : Live} {i j k : Nat}

def Sole (xs : List Nat) (i : Nat) := xs ≠ [] ∧ ∀ j ∈ xs, j = i

theorem single (i : Nat) : Sole [i] i := by simp [Sole]

theorem Sole.head (h : Sole xs i) : ∃ tail, xs = i :: tail ∧ ∀ j ∈ tail, j = i := by
  cases xs
  · exact (h.1 rfl).elim
  rename_i x rest
  cases h.2 x List.mem_cons_self
  exact ⟨_,rfl,fun _ member => h.2 _ (.tail _ member)⟩

theorem Sole.narrow (hi : Sole b.parents i) (fit : Typing.Weakens slot a b) : Sole a.parents i :=
  ⟨fun eq => hi.1 ((Typing.States.empty fit).mp eq),fun x mem => hi.2 x (Typing.States.parents fit mem)⟩

private theorem visited {xs : List Nat} {seen : Std.HashSet Nat} (known : ∀ i ∈ xs, seen.contains i) :
    remainingParents.visit f ends xs seen kept = kept.reverse := by
  induction xs with
  | nil => rw [remainingParents.visit]
  | cons x xs ih =>
    rw [remainingParents.visit,if_pos (known x List.mem_cons_self)]
    exact ih fun i mem => known i (.tail _ mem)

theorem transferred (links : Sole xs j) (next : Sole f[j]!.parents k) (different : j ≠ k) :
    remainingParents f [j] xs = [k] := by
  obtain ⟨tail,rfl,ends⟩ := links.head
  obtain ⟨more,first,parents⟩ := next.head
  rw [remainingParents,remainingParents.visit,if_neg (by simp),if_pos (by simp),first,List.cons_append,
    remainingParents.visit,if_neg (by simp [different]),if_neg (by simp [Ne.symm different]),visited]
  · rfl
  intro i hit
  rcases List.mem_append.mp hit with live | old
  · simp [parents _ live]
  simp [ends _ old]

private theorem duplicated (xs : List Nat) (same : ∀ x ∈ xs, x = i) : List.eraseDups.loop xs [i] = [i] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases same x List.mem_cons_self
    simp only [List.eraseDups.loop]
    simpa using ih (fun _ h => same _ (.tail _ h))

theorem Sole.unique (h : Sole xs i) : xs.eraseDups = [i] := by
  obtain ⟨tail,rfl,parent⟩ := h.head
  exact duplicated tail parent

theorem Sole.flatMap (h : Sole xs j) (next : Sole (g j) k) : Sole (xs.flatMap g) k := by
  constructor
  · obtain ⟨tail,rfl,_⟩ := h.head
    simp [next.1]
  intro q got
  obtain ⟨p,link,used⟩ := List.mem_flatMap.mp got
  rw [h.2 _ link] at used
  exact next.2 _ used

theorem cell (f : Live) (i : Nat) : (f[i]?.getD .vacant) = f[i]! := by
  cases h : f[i]? <;> simp [getElem!_def,h] <;> rfl

theorem rebased (links : Sole f[i]!.parents j) (next : Sole f[j]!.parents k) :
    Typing.promote f [j] i = .borrowed k := by
  have next_ : Typing.remaining f [j] 1 j = f[j]!.parents := by
    simp [Typing.remaining,cell,next.1]
  have paths : (f[i]!.parents.flatMap (Typing.remaining f [j] 1)).eraseDups = [k] :=
    (links.flatMap (by rw [next_]; exact next)).unique
  obtain ⟨_,head,_⟩ := links.head
  have active : f[i]!.parents.any [j].contains := by rw [head]; simp
  simp [Typing.promote,cell,active,paths,SlotState.fromOrigins,LoanOrigin.choices]

def Active (f : Live) (ending : List Nat) (i : Nat) := f[i]!.parents.any ending.contains

def Direct (f : Live) (ending : List Nat) (i : Nat) :=
  Active f ending i = false ∨ ∃ j k, ending = [j] ∧ j ≠ k ∧ Sole f[i]!.parents j ∧ Sole f[j]!.parents k

theorem inactive (off : Active f ends i = false) : Typing.promote f ends i = f[i]! := by
  unfold Active at off
  simp [Typing.promote,cell,off]

private theorem narrower (fit : Typing.Fits g a b) (i : Nat) : Typing.Weakens (g.slot i) a[i]! b[i]! := by
  simpa [cell] using fit.get i

theorem inactive_of_fits (fit : Typing.Fits g a b) (off : Active b ends i = false) : Active a ends i = false :=
  List.any_eq_false.mpr fun _ hit => List.any_eq_false.mp off _ (Typing.States.parents (narrower fit i) hit)

theorem Direct.narrow (h : Direct b ends i) (fit : Typing.Fits g a b) : Direct a ends i := by
  rcases h with off | ⟨j,k,rfl,diff,src,dst⟩
  · exact .inl (inactive_of_fits fit off)
  exact .inr ⟨j,k,rfl,diff,src.narrow (narrower fit i),dst.narrow (narrower fit j)⟩

theorem Direct.effects (h : Direct b ends i) (fit : Typing.Fits g a b) :
    (Typing.promote a ends i = a[i]! ∧ Typing.promote b ends i = b[i]!) ∨ Typing.promote a ends i = Typing.promote b ends i := by
  rcases h with off | ⟨j,k,rfl,_,src,dst⟩
  · exact .inl ⟨inactive (inactive_of_fits fit off),inactive off⟩
  exact .inr ((rebased (src.narrow (narrower fit i)) (dst.narrow (narrower fit j))).trans (rebased src dst).symm)

def Ready (g : Typing.Env) (f : Live) (op : Op) := ∀ i ∈ Typing.returnedWindows g, Direct f (Typing.endingSlots op) i

theorem Ready.narrow (h : Ready g b op) (fit : Typing.Fits g a b) : Ready g a op := fun i mem => (h i mem).narrow fit

end Vive.Core.Check.Flow.Retirement
