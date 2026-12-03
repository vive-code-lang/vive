-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Forms
import ViveProofs.CoreSyntax.Composition.Partition

/-! A composition has at least one declaration. Every interval
    contains a Surface logical program, a physical form, or only
    Surface trivia. A pure Surface program retains its own profile. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Closed Sentence)
open Ebnf (Reference)

def Trivia (path text : String) :=
  ∃ ts, Vive.Surface.lexMixed path text 1 = .ok ts ∧ ts.toList.map (·.text) = ["<eof>"]

instance : Decidable (Trivia path text) := found _ _ (fun _ => inferInstance)

def Declaration (sg cg : Rules) (ctx : Context) (path : String) (p : Part) :=
  Physical sg cg ctx path p.head p.tail ∨ Sentence sg "logical-program" path p.text .logical

def declaration (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :
    DecidablePred (Declaration sg r.rules ctx path) := fun p =>
  letI := physical c r ctx path p.head p.tail
  letI := sentence c "logical-program" path p.text .logical
  inferInstanceAs (Decidable (_ ∨ _))

def Cover (sg cg : Rules) (ctx : Context) (path : String) (parts : List Part) :=
  (∀ p ∈ parts, Declaration sg cg ctx path p ∨ Trivia path p.text) ∧
    ∃ p ∈ parts, Declaration sg cg ctx path p

def cover (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) (ps : List Part) :
    Decidable (Cover sg r.rules ctx path ps) :=
  letI := declaration c r ctx path
  inferInstanceAs (Decidable ((∀ p ∈ ps, Declaration sg _ _ _ p ∨ Trivia path p.text) ∧ ∃ p ∈ ps, Declaration sg _ _ _ p))

def Joined (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Cover sg cg ctx path (partition (rows text))

def joined (c : Closed sg) (r : Reference md) (path text : String) (ctx : Context := {}) :
    Decidable (Joined sg r.rules path text ctx) := cover c r ctx path (partition (rows text))

theorem Joined.parts (h : Joined sg cg path text ctx) :
    ∃ ps, Cover sg cg ctx path ps ∧ ps.flatMap Part.source = rows text ∧ printRows (ps.flatMap Part.source) = text :=
  ⟨_,h,partition_rows _,reconstruct _⟩

def Program (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Sentence sg "program" path text ∨ Joined sg cg path text ctx

end ViveProofs.CoreSyntax.Composition
