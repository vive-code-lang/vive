-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TableOffsets
import ViveProofs.CoreSyntax.Physical.Tables.Source

/-! On a decoded token the physical offset scan advances by
    exactly the number of words that token contributed. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Source (Line)
open Vive.Source.TableOffsets (advance point)
open Vive.Core (WordWidth)

abbrev Values (w : WordWidth) (row : Line) := Series (Entry w) row.words
abbrev Decoding (w : WordWidth) := Types.Each (Values w)

private theorem size (bs : List UInt8) (n : Nat) :
    bs.foldl (fun n _ => n+1) n = n + bs.length := by
  induction bs generalizing n with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons,ih]; simp; omega

private theorem step (src : Entry w item vals) :
    advance (spelling w) loc count item = .ok (count + vals.length) := by
  cases src with
  | one s _ => simp [advance,s.unquoted]
  | bytes src =>
    have total := (Grammar.ByteLiterals.fold_iff (emit := fun n _ => n+1) (acc := count)).mpr
      ⟨_,src,(size _ count).symm⟩
    simp [advance,spelling,src.quoted,total,Except.mapError]

theorem count (src : Series (Entry w) tokens vals) (pos : Nat) :
    tokens.foldlM (advance (spelling w) loc) pos = .ok (pos + vals.length) := by
  induction tokens generalizing pos vals with
  | nil =>
    obtain ⟨_,bits,rfl⟩ := src
    cases bits; rfl
  | cons x xs ih =>
    obtain ⟨a,b,first,tail,rfl⟩ := src.split
    rw [List.foldlM_cons,step first]
    simpa [bind,Except.bind,Nat.add_assoc] using ih tail (pos + a.length)

theorem next (src : Values w line vals) :
    Vive.Source.TableOffsets.append (spelling w) (n,arr) line =
      .ok (n+vals.length,arr.push (point line (n+vals.length))) := by
  simp [Vive.Source.TableOffsets.append,count src,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
