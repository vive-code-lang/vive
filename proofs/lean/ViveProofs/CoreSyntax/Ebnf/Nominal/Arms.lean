-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words
import ViveProofs.CoreSyntax.Physical.Nominal.Cases
import ViveProofs.CoreSyntax.Physical.Nominal.Vtable

/-! Both variant cases and physical callback declarations give a
    sequence of named arms with ordered packed slot arguments. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar.Rule (ref many)
open Physical.Nominal (Sections Slots Cases Interface initial)

private def separate (xs : List (List String)) := xs.flatMap ("|" :: ·)

private theorem separated (ws : List String) (xs : List (List String)) :
    Sections.print (ws::xs) = ws ++ separate xs := by
  induction xs generalizing ws with
  | nil => simp [Sections.print,separate]
  | cons x xs ih => simp [Sections.print,separate,ih]

private theorem rest (h : ∀ x ∈ xs, Written g (ref "storage-arm") x) :
    Written g (many more) (separate xs) := by
  induction xs with
  | nil => exact Written.nil
  | cons x xs ih =>
    have first := (Written.lit "|").seq (h x (.head _))
    exact first.more (ih fun y m => h y (.tail _ m))

namespace Rules

theorem sections (r : Rules g) (s : Sections ws parts) (h : ∀ x ∈ parts, Written g (ref "storage-arm") x) :
    Written g (ref "storage-arms") ws := by
  rw [←s.original]
  cases parts with
  | nil => exact (s.atLeastOne rfl).elim
  | cons x xs =>
    rw [separated]
    have all := (h x (.head _)).seq (rest (xs := xs) (fun y mem => h y (.tail _ mem)))
    exact all.grant (r.forms _ arms (by simp [shapes]))

theorem item (r : Rules g) (n : Header.Name w) (slots_ : Slots scope ps loc ws ss) :
    Written g (ref "storage-arm") (w :: ws) :=
  ((Written.name n).seq (r.payload slots_)).grant (r.forms _ arm (by simp [shapes]))

theorem callbacks (r : Rules g) (ok : Interface scope raw ws out) :
    Written g (ref "storage-arms") ws := by
  obtain ⟨_,_,_,parts,each,_⟩ := ok
  apply r.sections parts
  intro x mem
  obtain ⟨_,_,_,_,_,rfl,n,ss,_⟩ := each.left mem
  exact r.item n ss

theorem alternatives (r : Rules g) (ok : Cases scope raw ws as) :
    Written g (ref "storage-arms") (initial ws) := by
  obtain ⟨_,parts,each,_⟩ := ok
  apply r.sections parts
  intro x mem
  obtain ⟨_,_,_,rfl,n,ss,_⟩ := each.left mem
  exact r.item n ss

theorem choice (r : Rules g) (ok : Cases scope raw ws as) (ending : Written g tail suffix) :
    Written g (.seq (mod "=") (.seq (ref "storage-arms") tail)) (ws ++ suffix) := by
  have clauses := (r.alternatives ok).seq ending
  unfold initial at clauses
  split at clauses
  · exact (Written.lit "=").present.seq clauses
  · exact Written.absent.seq clauses

end Rules
end ViveProofs.CoreSyntax.Ebnf.Nominal
