-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import ViveProofs.CoreSyntax.Ebnf.Packed
import ViveProofs.Text.Signed

namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (literal token ref)
open Vive.Core (decimalInt? IntRep)
local infixr:50 " ∥ " => Rule.alt

def signed := Rule.seq (Rule.optional (literal "-")) (token "NAT")
def integer := literal "i8" ∥ literal "u8" ∥ literal "i16" ∥ literal "u16" ∥
  literal "i32" ∥ literal "u32" ∥ literal "i64" ∥ literal "u64"

structure Numbers (g : Rules) : Prop where
  bound : g.lookup "signed-bound" = some signed
  fixed : g.lookup "integer-type" = some integer

instance : Decidable (Numbers g) :=
  decidable_of_iff (g.lookup "signed-bound" = some signed ∧ g.lookup "integer-type" = some integer)
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun h => ⟨h.bound,h.fixed⟩⟩

theorem Numbers.bound_iff (linked : Numbers g) :
    Packed g (ref "signed-bound") s ↔ ∃ n, Text.Signed s n := by
  rw [Packed.ref_iff linked.bound]
  constructor
  · rintro ⟨ws,body,rfl⟩
    obtain ⟨l,r,rfl,left,right⟩ := sequence.mp body
    obtain ⟨t,n,rfl,h⟩ := number_iff.mp right
    rw [pack_append,pack_one]
    rcases optional.mp left with rfl | mark
    · rw [pack_nil,String.empty_append]; exact ⟨_,.plain h⟩
    · rw [literal_iff.mp mark,pack_one]; exact ⟨_,.minus h⟩
  · rintro ⟨_,s⟩
    cases s with
    | plain t =>
      have h : Packed g signed ("" ++ _) := Packed.absent.seq (Packed.num t)
      simpa using h
    | minus t => exact (Packed.lit "-").present.seq (Packed.num t)

theorem signed_bound_iff (linked : Numbers g) :
    Packed g (ref "signed-bound") s ↔ (decimalInt? s).isSome := by
  rw [linked.bound_iff,Option.isSome_iff_exists]
  simp only [Text.decimalInt_iff]

theorem integer_type_iff (linked : Numbers g) :
    Packed g (ref "integer-type") s ↔ (IntRep.ofName? s).isSome := by
  rw [Packed.ref_iff linked.fixed]
  simp only [integer,Packed.alt_iff,Packed.lit_iff]
  unfold IntRep.ofName? IntRep.byName?
  split <;> simp_all

theorem Numbers.spelling (linked : Numbers g) (r : IntRep) : Packed g (ref "integer-type") r.spelling := by
  rw [integer_type_iff linked]
  rcases r with ⟨s,w⟩
  cases s <;> cases w <;> rfl

end ViveProofs.CoreSyntax.Ebnf
