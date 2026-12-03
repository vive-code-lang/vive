-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Arms
import Vive.Compiler.Correspondence.Lexical.Evaluate

/-! Reconstruct the selected source arm from the tag facts on a path.
    A successful search proves its choice for every admitted input. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Arms

private def equal? (f : Facts) (x : Term) (n : Nat) :
    Option (Decision f fun v => (x.eval v).toNat = n) :=
  if h : n < 2^64 then
    (f.decide? ⟨.equal,x,.lit n.toUInt64⟩).map fun d => d.iff fun _ => by
      simp [Test.holds,Core.IR.WordRelation.holds,Term.eval,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]
  else some ⟨false,fun v _ => by have := (x.eval v).toNat_lt; simp; omega⟩

private def accepts? (f : Facts) (a : Arm) (xs : Terms) :
    Option (Decision f fun v => a.accepts (xs.eval v)) :=
  match h : a.tag, xs with
  | none, _ => some ⟨true,fun _ _ => by simp [Arm.accepts,h]⟩
  | some _, [] => some ⟨false,fun _ _ => by simp [Arm.accepts,h]⟩
  | some n,x::_ => (equal? f x n).map fun d => d.iff fun _ => by simp [Arm.accepts,h]

private def find? (f : Facts) (arms : Arms) (xs : Terms) (more : List (Fin arms.size)) :
    Option {found : Option (Fin arms.size) // Fact f fun v => more.find? (fun j => arms[j].accepts (xs.eval v)) = found} :=
  match more with
  | [] => some ⟨none,fun _ _ => rfl⟩
  | i::tail => do
    match ← accepts? f arms[i] xs with
    | ⟨true,h⟩ => return ⟨some i,fun v hv => by
        dsimp only; rw [List.find?_cons]; simp only [(h v hv).mpr rfl]⟩
    | ⟨false,h⟩ =>
      let ⟨w,r⟩ ← find? f arms xs tail
      return ⟨w,fun v hv => by
        have no : arms[i].accepts (xs.eval v) = false := Bool.eq_false_iff.mpr (mt (h v hv).mp Bool.false_ne_true)
        dsimp only; rw [List.find?_cons,no]; exact r v hv⟩

def select? (f : Facts) (arms : Arms) (xs : Terms) :
    Option {i // Fact f fun v => arms.select (xs.eval v) = i} := find? f arms xs (List.finRange _)

end Arms

end Vive.Compiler.Correspondence.Lexical
