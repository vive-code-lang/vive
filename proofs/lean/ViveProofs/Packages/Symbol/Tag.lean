-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import ViveProofs.CoreSyntax.Types.Rendering.Arguments
import ViveProofs.Wire.Component

/-! The package encoder marks internal type constructors and nominal
    names with punctuation so each tag has one interpretation. -/
namespace ViveProofs.Packages.Symbol.Encoding
open Vive.Core.Native.Naming
open Vive.Core Vive.Compiler.Package CoreSyntax.Types.Rendering

inductive Tag where
  | plain (name : String)
  | escaped (kind : Char) (name : String)

def Tag.label : Tag → String
  | .plain name => name
  | .escaped kind name => symbolEscape kind name

def Tag.nominal (n : String) := if literalTag n then Tag.plain n else .escaped 'n' n

def Atom (s : String) := s.toList ≠ [] ∧ ∀ c ∈ s.toList, Literal c

def Provider (s : String) := workerPrefix.toList <+: s.toList

instance (s : String) : Decidable (Provider s) := by unfold Provider; infer_instance

theorem provider (rs : List Record) (q : CheckedProc) (i : ProcInstance) (ps : List String) :
    Provider (workerSymbol rs q i ps) := ⟨_,rfl⟩

def Tag.Recognized : Tag → Prop
  | .plain n => n.toList.head? ≠ some '!' ∧ ¬ Provider n ∧ Atom n
  | .escaped k _ => Literal k

instance (s : String) : Decidable (Atom s) := by unfold Atom Literal; infer_instance
instance (t : Tag) : Decidable t.Recognized := by cases t <;> unfold Tag.Recognized Literal <;> infer_instance

private theorem legal {s : String} (h : literalTag s) : (Tag.plain s).Recognized := by
  let p (c : Char) := !c.isWhitespace && c != ',' && c != '<' && c != '>'
  have all_ := Text.Suffix.all (i := 0) (Text.Suffix.start s) p
  simp only [literalTag,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨_,_⟩,full⟩,head⟩,sep⟩,body⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro bad
    have marked : s.startsWith "!" := (Text.startsWith_iff _ _).mpr (by
      cases q : s.toList with
      | nil => rw [q] at bad; cases bad
      | cons c cs => rw [q] at bad; cases Option.some.inj bad; exact ⟨cs,rfl⟩)
    rw [head] at marked; cases marked
  · rintro ⟨rest,eq⟩
    have ok := (Text.startsWith_iff s workerPrefix).mpr ⟨rest,eq.symm⟩
    rw [sep] at ok; cases ok
  · intro eq
    have empty : s = "" := congrArg String.mk eq
    rw [empty] at full; cases full
  change s.all p at body
  rw [String.all,String.any,Bool.not_eq_true'] at body
  intro c m
  simpa [Literal,p,and_assoc] using all_.mp body c m

theorem Tag.nominal_recognized (n : String) : (Tag.nominal n).Recognized := by
  unfold nominal
  split
  · exact legal ‹_›
  · change Literal 'n'; unfold Literal; decide

private theorem printed (h : Wire.Component.NameChar c) : Literal c := by
  unfold Literal
  refine ⟨?_,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro bad
    simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at bad
    rcases bad with (((rfl|rfl)|rfl)|rfl) <;> unfold Wire.Component.NameChar at h <;> contradiction
  all_goals rintro rfl; unfold Wire.Component.NameChar at h; contradiction

theorem Tag.Recognized.atom {t : Tag} (h : t.Recognized) : Atom t.label := by
  cases t with
  | plain => exact h.2.2
  | escaped k s =>
    change ('!' :: k :: (Vive.Identifier.component s).toList) ≠ [] ∧ _
    refine ⟨by simp,?_⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · unfold Literal; decide
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    exact printed (Wire.Component.alphabet m)

theorem Tag.Recognized.separate {t : Tag} (h : t.Recognized) : ¬ Provider t.label := by
  cases t with
  | plain => exact h.2.1
  | escaped =>
    rintro ⟨xs,bad⟩
    have : 'v' = '!' := (List.cons.inj bad).1
    contradiction

theorem Tag.Recognized.unique {x y : Tag} (hx : x.Recognized) (hy : y.Recognized) (h : x.label = y.label) : x = y := by
  cases x <;> cases y
  · exact congrArg Tag.plain h
  · exact (hx.1 (congrArg (fun s : String => s.toList.head?) h)).elim
  · exact (hy.1 (congrArg (fun s : String => s.toList.head?) h.symm)).elim
  · rename_i a n b m
    have same : '!' :: a :: (Vive.Identifier.component n).toList = '!' :: b :: (Vive.Identifier.component m).toList :=
      congrArg String.toList h
    obtain ⟨rfl,tail⟩ := List.cons.inj (List.cons.inj same).2
    rw [Wire.Component.injective.mp (congrArg String.mk tail)]

end ViveProofs.Packages.Symbol.Encoding
