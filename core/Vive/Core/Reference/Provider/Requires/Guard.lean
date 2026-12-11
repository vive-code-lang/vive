-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Rules

/-! A local proof that reaching a protected instruction means that
    the immediately preceding call succeeded with specific operands. -/
namespace Vive.Core.Reference.Provider.Requires

def callsWith (name : String) (xs : List Nat) : Op → Bool
  | .call child _ ys ws => child == name && ys == xs && ws.isEmpty
  | _ => false

theorem callsWith_spec (known : callsWith name xs op = true) : ∃ ts, op = .call name ts xs [] := by
  unfold callsWith at known
  split at known <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq,List.isEmpty_iff] at known
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := known
  exact ⟨_,rfl⟩

def enters (name : String) (xs : List Nat) (pc : Nat) : Instr → Bool
  | .jump k => k != pc
  | .step op y n => n != pc && (y != pc || callsWith name xs op)
  | _ => true

def guarded (q : CheckedProc) (name : String) (xs : List Nat) (pc : Nat) : Bool :=
  pc != 0 && q.code.all (enters name xs pc)

private theorem present {i : Nat} (yes : guarded q name xs pc) (site : q.code[i]? = some ins) :
    enters name xs pc ins := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact Array.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 _ bound

private theorem branch {i : Nat} {status : Bool} (yes : guarded q name xs (if status then y else n))
    (site : q.code[i]? = some (.step op y n)) :
    (status : Bool) = true ∧ ∃ ts, op = .call name ts xs [] := by
  have h := present yes site
  cases status <;> simp [enters] at h
  exact ⟨rfl,callsWith_spec h.2⟩

theorem Trail.preceding {path : Interleaving.Hosted.Path p policy q start pc s}
    (seen : Trail path log) (yes : guarded q name xs pc = true) :
    ∃ i : Nat, ∃ ts no saved before after child out,
      q.code[i]? = some (.step (.call name ts xs []) pc no) ∧
      (∃ path : Interleaving.Hosted.Path p policy q start i saved, Trail path before) ∧
      p.findProc? name = some child ∧ Returned p policy child (gatherArgs saved xs) true out after ∧
      s = SlotTransfer.restored saved xs out ∧ log = before ++ after := by
  cases seen with
  | entry => simp [guarded] at yes
  | @jump _ _ _ _ _ _ _ site _ =>
    have := present yes site
    simp [enters] at this
  | @op _ _ _ _ _ _ _ _ _ site _ _ ran _ =>
    obtain ⟨_,_,rfl⟩ := branch yes site
    contradiction
  | @denied _ _ _ _ _ _ _ _ _ site can _ =>
    have := (branch (status := false) yes site).1
    contradiction
  | @scheduled _ _ _ _ _ _ _ _ _ site _ _ act _ =>
    obtain ⟨_,_,rfl⟩ := branch yes site
    cases act
  | @refused _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ =>
    have := (branch (status := false) yes site).1
    contradiction
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ prep found _ ret earlier child =>
    obtain ⟨rfl,_,eq⟩ := branch yes site
    cases eq
    rw [prepare_empty] at prep
    cases prep
    exact ⟨_,_,_,_,_,_,_,_,site,⟨_,earlier⟩,Checked.findProc?_eq _ _ ▸ found,.managed child ret,rfl,rfl⟩
  | @native _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ prep found earlier given impl =>
    obtain ⟨rfl,_,eq⟩ := branch yes site
    cases eq
    rw [prepare_empty] at prep
    cases prep
    exact ⟨_,_,_,_,_,_,_,_,site,⟨_,earlier⟩,Checked.findProc?_eq _ _ ▸ found,.native impl given,rfl,rfl⟩

end Vive.Core.Reference.Provider.Requires
