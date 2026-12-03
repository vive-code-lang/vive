-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Flow
import ViveProofs.Parser.Family.Output.Each

/-! The shared template copy loop. Its success is an ordered
    rendering of every row. Its failure points to the first row
    whose rendering failed, after an exact successful prefix. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer copy)

namespace Output

def Reader (f : Nat → Except String ExpandedRow) (r : Nat → ExpandedRow → Prop) := ∀ i x, f i = .ok x ↔ r i x

private theorem folded (rd : Reader f rule) :
    copy f i n base = .ok out ↔ ∃ rows, Each rule i n rows ∧ rows.foldl Buffer.add base = out := by
  induction n generalizing i base with
  | zero =>
    constructor
    · intro h; exact ⟨[],.empty,Except.ok.inj h⟩
    · rintro ⟨_,h,rfl⟩; cases h; rfl
  | succ n ih =>
    rw [copy]
    constructor
    · intro success
      obtain ⟨row,hit,rest⟩ := Vive.Core.Result.bind_ok success
      obtain ⟨rows,tail,eq⟩ := ih.mp rest
      exact ⟨row::rows,.next ((rd ..).mp hit) tail,eq⟩
    · rintro ⟨_,h,eq⟩
      cases h with
      | next row tail =>
        rw [(rd ..).mpr row]
        exact ih.mpr ⟨_,tail,eq⟩

theorem copy_iff (rd : Reader f rule) :
    copy f i n base = .ok out ↔ ∃ rows, Each rule i n rows ∧ Flow base rows out := by
  simp only [folded rd,flow_iff]

theorem copy_error (rd : Reader f r) (bad : copy f i n s = .error e) :
    ∃ rows, rows.length < n ∧ Each r i rows.length rows ∧ f (i+rows.length) = .error e := by
  induction n generalizing i s with
  | zero => cases bad
  | succ n ih =>
    rw [copy] at bad
    cases picked : f i with
    | error issue =>
      rw [picked] at bad
      cases bad
      exact ⟨[],by simp,.empty,picked⟩
    | ok row =>
      rw [picked] at bad
      obtain ⟨rows,live,ps,err⟩ := ih bad
      refine ⟨row::rows,by simp [live],.next ((rd ..).mp picked) ps,?_⟩
      simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using err

theorem Reader.unique (h : Reader f rule) : ∀ i x y, rule i x → rule i y → x = y := by
  intro i x y a b
  exact Except.ok.inj (((h ..).mpr a).symm.trans ((h ..).mpr b))

end Output

end ViveProofs.Parser.Family
