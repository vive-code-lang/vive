-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Cell
import Vive.Core.Reference.Provider.Assets

namespace Vive.Core.Reference.Provider.Shared
open Ownership

private noncomputable def contents (a : Asset) (cell : Cell) := weight (a.value ∘ Prod.snd) cell.contents

/-- A mathematical sum over the word-sized handle space. The bank
    lookup and handoff are executable. This sum is proof-only. -/
noncomputable def bond (bank : σ → Bank) (host : σ) (a : Asset) :=
  weight (fun key => contents a (bank host (UInt64.ofNat key))) (List.range (2^64))

theorem Posting.account {x : Posting} (move : x.moves (bank before) (bank after)) (a : Asset) :
    bond bank before a + a.slot x.sent = bond bank after a + a.slot x.received := by
  have same (i) (bound : i < 2^64) (away : i ≠ x.key.toNat) :
      contents a (bank before (UInt64.ofNat i)) = contents a (bank after (UInt64.ofNat i)) := by
    have neq : x.key ≠ UInt64.ofNat i := by
      intro wrong
      rw [wrong,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound] at away
      exact away rfl
    obtain ⟨_,_,updated⟩ := move
    rw [updated,install,if_neg neq]
  have exactOne := delta (2^64) x.key.toNat (fun i => contents a (bank before (UInt64.ofNat i)))
    (fun i => contents a (bank after (UInt64.ofNat i))) (UInt64.toNat_lt _) same
  simp only [UInt64.ofNat_toNat] at exactOne
  have across := congrArg (weight (a.value ∘ Prod.snd)) (Posting.balanced move x.key)
  have part (v : Option Value) : weight (a.value ∘ Prod.snd) (v.map (x.element,·)).toList = a.slot v := by
    cases v <;> simp
  simp only [weight.append,Posting.sentAt,Posting.receivedAt,↓reduceIte,part] at across
  change contents a (bank before x.key) + _ = _ + contents a (bank after x.key) at across
  unfold bond
  omega

end Vive.Core.Reference.Provider.Shared
