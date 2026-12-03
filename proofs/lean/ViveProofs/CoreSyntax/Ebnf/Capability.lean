-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Atom
import ViveProofs.CoreSyntax.Protocol.Profile
import ViveProofs.CoreSyntax.Ebnf.Packed

/-! The publication and transaction lexical classes use the same
    state spellings as the stock library parser. A packed capability
    is precisely an individually recognizable grant marker. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (token literal ref)
open Vive.Std (Library)
open Vive.Std.GrantSyntax (publicationName transactionName publication transaction)
open Vive.Std.Primitives (grantCut? grants)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

theorem token_iff : Accepts g (token kind) ws ↔ ∃ w, ws = [w] ∧ vocabulary.token kind w := by
  constructor
  · intro h; cases h with | token ok => exact ⟨_,rfl,ok⟩
  · rintro ⟨_,rfl,ok⟩; exact .token ok

private theorem success (r : Except String α) : r.isOk ↔ ∃ x, r = .ok x := by
  cases r <;> simp [Except.isOk,Except.toBool]

private theorem state {label : α → String} {read : String → Except String α}
    (contract : ∀ w x, read w = .ok x ↔ w = label x) :
    (∃ w, ws = [w] ∧ (read w).isOk) ↔ ∃ x, ws = [label x] := by
  simp only [success,contract]
  exact ⟨fun ⟨_,eq,x,w⟩ => ⟨x,w ▸ eq⟩,fun ⟨x,h⟩ => ⟨_,h,x,rfl⟩⟩

theorem publication_iff : Accepts g (token "PUBSTATE") ws ↔ ∃ p, ws = [publicationName p] :=
  token_iff.trans (state (fun _ _ => Protocol.publication_iff))

theorem transaction_iff : Accepts g (token "TXNSTATE") ws ↔ ∃ t, ws = [transactionName t] :=
  token_iff.trans (state (fun _ _ => Protocol.transaction_iff))

theorem side_iff : Accepts g (token "CUT-CAPABILITY") ws ↔ ∃ w, ws = [w] ∧ Protocol.CutWord w := by
  rw [token_iff]
  change (∃ w, ws = [w] ∧ (w.startsWith "@" && (grantCut? Library.all [w]).isOk)) ↔ _
  simp only [Bool.and_eq_true,success,←Protocol.cut_atom]

def capability := literal "@tx" ∥ literal "@rx" ∥ literal "@pub:" ⋅ token "PUBSTATE" ∥ literal "@txn:" ⋅ token "TXNSTATE"

abbrev Capability (g : Rules) := g.lookup "capability" = some capability

namespace Capability

theorem terms (r : Capability g) : Accepts g (ref "capability") ws ↔ ws = ["@tx"] ∨ ws = ["@rx"] ∨
    (∃ p, ws = ["@pub:",publicationName p]) ∨ ∃ t, ws = ["@txn:",transactionName t] := by
  have prefix_ {α : Type} (tag : String) (spell : α → String) :
      (∃ rest, ws = tag::rest ∧ ∃ value, rest = [spell value]) ↔ ∃ value, ws = [tag,spell value] := by
    exact ⟨fun ⟨_,eq,x,suffix⟩ => ⟨x,suffix ▸ eq⟩,fun ⟨x,eq⟩ => ⟨_,eq,x,rfl⟩⟩
  simp only [reference r,capability,choice,literal_iff,keyword,publication_iff,transaction_iff,prefix_]

private theorem both (a b : String) : pack [a,b] = a ++ b := by apply String.ext; simp [pack]

theorem packed_iff (r : Capability g) : Packed g (ref "capability") w ↔ Protocol.GrantWord w := by
  simp only [Packed,terms r]
  constructor
  · rintro ⟨_,rfl | rfl | ⟨p,rfl⟩ | ⟨t,rfl⟩,rfl⟩
    · exact .inl (pack_one _)
    · exact .inr (.inl (pack_one _))
    · exact .inr (.inr (.inl ⟨p,both ..⟩))
    · exact .inr (.inr (.inr ⟨t,both ..⟩))
  · rintro (rfl | rfl | ⟨p,rfl⟩ | ⟨t,rfl⟩)
    · exact ⟨_,.inl rfl,(pack_one _).symm⟩
    · exact ⟨_,.inr (.inl rfl),(pack_one _).symm⟩
    · exact ⟨_,.inr (.inr (.inl ⟨p,rfl⟩)),(both ..).symm⟩
    · exact ⟨_,.inr (.inr (.inr ⟨t,rfl⟩)),(both ..).symm⟩

theorem reader_iff (r : Capability g) :
    Packed g (ref "capability") w ↔ w.startsWith "@" ∧ ∃ x, grants Library.all [w] = .ok x :=
  (packed_iff r).trans Protocol.grant_atom

theorem written (r : Capability g) (h : Protocol.Written imports ws caps) (mem : w ∈ ws) :
    Packed g (ref "capability") w := (packed_iff r).mpr (h.atom mem)

def Boundaries (g : Rules) (s : Vive.Source.Signature) :=
  ∀ w ∈ Protocol.incoming s ++ Protocol.outgoing s s.ok ++ Protocol.outgoing s s.err, Packed g (ref "capability") w

theorem all (r : Capability g) (h : Protocol.Authority libs s caps) : Boundaries g s := by
  intro w mem
  rcases List.mem_append.mp mem with first | err
  · rcases List.mem_append.mp first with entry | ok
    · exact r.written h.1 entry
    · exact r.written h.2.1 ok
  · exact r.written h.2.2 err

theorem resolved (r : Capability g) (worker : Linked.Worker v m d p) : Boundaries g worker.source.frame :=
  r.all worker.authority

end Capability
end ViveProofs.CoreSyntax.Ebnf

