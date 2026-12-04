-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Checked

/-! Compute symbolic word selections and leading/trailing bit counts.
    A variant carries its tag and a padded payload, including any
    original argument words restored by a labelled operation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
private theorem bound {x : Option α} (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x
  · cases h
  · exact ⟨_,rfl,h⟩

private theorem contains_word {a : PacketForm} (ok : a.Fits v xs) (hit : xs[i]? = some w) : Word v (a.cell i) w := by
  intro t h
  exact Option.some.inj ((ok.value h).symm.trans hit)

def form (op : WordForm) (p : PacketForm) : Option Term := do
  match op with
  | .count side => return .count side (←p.cell 0)
  | .select cmp => return Term.choose (Test.ofCmp cmp (←p.cell 0) (←p.cell 1)) (←p.cell 2) (←p.cell 3)

private theorem picked (ok : PacketForm.Fits v p [a,b,x,y]) : Word v (form (.select k) p) (if k.eval a b then x else y) := by
  intro t h
  obtain ⟨u,left,h⟩ := bound h
  obtain ⟨w,right,h⟩ := bound h
  obtain ⟨yes,pass,h⟩ := bound h
  obtain ⟨no,fail,h⟩ := bound h
  cases Option.some.inj h
  have l : u.eval v = a := contains_word ok (i := 0) rfl left
  have r : w.eval v = b := contains_word ok (i := 1) rfl right
  have f : yes.eval v = x := contains_word ok (i := 2) rfl pass
  have g : no.eval v = y := contains_word ok (i := 3) rfl fail
  simp only [Term.eval_choose,Test.holds_cmp,l,r,f,g]

private theorem counted (ok : PacketForm.Fits v p [x]) : Word v (form (.count side) p) (side.count x) := by
  intro t h
  obtain ⟨e,hit,h⟩ := bound h
  cases Option.some.inj h
  have eq : e.eval v = x := contains_word ok (i := 0) rfl hit
  simp [Term.eval,eq]

theorem applied {op : WordForm} (fit : PacketForm.Fits v p xs) (answer : op.eval xs = some ws) :
    PacketForm.Fits v (.atom (form op p)) ws := by
  unfold WordForm.eval at answer
  split at answer <;> cases answer
  · exact .cons (picked fit) .nil
  · exact .cons (counted fit) .nil

def shaped (op : WordForm) (xs : Outputs.Group env args) : Summary env (.form op args) where
  cases_ := follow xs.cases_ (fun form_ => unit (.atom (form op form_)))
  covers := by
    intro _ _ _ _ scope run
    rw [Scalar.value] at run
    obtain ⟨_,_,_,values,end_,_⟩ := (Computation.run_thenSome ..).mp run
    exact (xs.covers scope values).follow (fun _ fit => Possible.unit (applied fit (result end_)))

namespace PacketForm

def pad : Nat → PacketForm → PacketForm
  | 0,p => p
  | n+1,any => cons none (pad n any)
  | n+1,nil => cons (some (.lit 0)) (pad n nil)
  | n+1,cons t p => cons t (pad n p)

theorem Fits.pad (ok : Fits v p xs) (n : Nat) : Fits v (pad n p) (xs ++ List.replicate (n-xs.length) 0) := by
  induction n generalizing p xs with
  | zero => simpa [PacketForm.pad] using ok
  | succ n ih =>
    cases ok with
    | any =>
      cases xs with
      | nil => exact .cons Word.any (ih (xs := []) .any)
      | cons a t => simpa [PacketForm.pad] using Fits.cons (x := a) Word.any (ih (xs := t) .any)
    | nil => exact .cons (Word.term rfl) (ih (xs := []) .nil)
    | cons a b => simpa [PacketForm.pad] using Fits.cons a (ih b)

end PacketForm

def variant (tag size : Nat) (xs : Outputs.Group env args) : Summary env (.variant tag size args) where
  cases_ := follow xs.cases_ (fun p => unit (.cons (some (.lit tag.toUInt64)) (p.pad size)))
  covers := by
    intro _ _ _ _ scope go
    rw [Scalar.value] at go
    obtain ⟨_,_,_,values,end_,_⟩ := (Computation.run_thenSome ..).mp go
    cases Option.some.inj (result end_)
    exact (xs.covers scope values).follow (fun _ ok => Possible.unit (.cons (Word.term rfl) (ok.pad size)))

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
