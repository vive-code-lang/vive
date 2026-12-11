-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Places
import ViveProofs.CoreSyntax.Ebnf.Capability
import ViveProofs.CoreSyntax.Ebnf.FrameRef
import ViveProofs.CoreSyntax.Ebnf.Segments

/-! A physical entry item can occupy two words when passed by
    value. A group reference and a protocol marker each occupy a
    single word at either boundary. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Grammar (Rules)
open Grammar.Rule (ref many)
open Vive.Source (Field)

structure Syntax (g : Rules) : Prop where
  rules : OrdinaryRules g
  frames : FrameRules g
  grants : Capability g

def Special (w : String) := FrameRules.RefWords w ∨ Protocol.GrantWord w

theorem Syntax.special_iff (s : Syntax g) : Packed g special w ↔ Special w := by
  rw [special,Packed.alt_iff,s.frames.reference_iff,s.grants.packed_iff]
  rfl

def ResultWord (w : String) := PlaceWord false w ∨ Special w

theorem Syntax.result_iff (s : Syntax g) : Packed g (ref "exit-item") w ↔ ResultWord w := by
  rw [Packed.ref_iff s.rules.exitItem,exitItem,Packed.alt_iff,s.special_iff,live,place_iff]
  rfl

def passing (v : Bool) := if v then ["val"] else []

theorem Syntax.formal_word (s : Syntax g) (v : Bool) (word : PlaceWord true w) :
    Written g (ref "formal") (passing v ++ [w]) :=
  .ref s.rules.formal ((Written.flag "val" v).seq (Written.packed (place_iff.mpr word)))

def Allowed : Field → Prop
  | .slot f => ∀ ty, f.type = some ty → TypeWord ty
  | .group w => FrameRules.RefWords w
  | .capability w => Protocol.GrantWord w

theorem declared (allow : Allowed (Header.typed n t v b)) : TypeWord t := by
  unfold Header.typed at allow
  split at allow
  · rename_i eq; rw [eq]; exact TypeWord.vacant
  · exact allow _ rfl

theorem Syntax.item (s : Syntax g) (read : Header.EntryItem w v f) (slot : Allowed f) :
    Written g (ref "entry-item") (passing (v == .value) ++ [w]) := by
  refine .ref s.rules.entryItem ?_
  cases read with
  | bare n => exact (s.formal_word _ (.inl n)).left
  | typed shape n _ _ => exact (s.formal_word _ (.typed n (declared slot) (fun _ => rfl) shape)).left
  | capability => exact (Written.packed (s.special_iff.mpr (.inr slot))).right
  | group => exact (Written.packed (s.special_iff.mpr (.inl slot))).right

private theorem many_items (s : Syntax g) (items : Header.Entry ws fs) (ok : ∀ f ∈ fs, Allowed f) :
    Written g (many (ref "entry-item")) ws := by
  induction items with
  | nil => exact Written.nil
  | ordinary _ f _ ih | value _ f _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact (s.item f a).more (ih b)

private theorem some_items (s : Syntax g) (items : Header.Entry ws fs) (full : ws ≠ []) (ok : ∀ f ∈ fs, Allowed f) :
    Written g entries ws := by
  cases items with
  | nil => contradiction
  | ordinary _ f tail | value _ f tail =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact (s.item f a).seq (many_items s tail b)

theorem Syntax.inputs (s : Syntax g) (items : Slots ws fs) (ok : ∀ f ∈ fs, Allowed f) :
    Written g (ref "signature-list") ws := by
  refine .ref s.rules.signature ?_
  obtain ⟨_,names,args⟩ := items
  rcases names with ⟨rfl,_⟩ | ⟨full,_,rfl⟩
  · exact (Written.lit "-").left
  · exact (some_items s args full ok).right

theorem Syntax.outputs (s : Syntax g) (out : Header.ExitClause ws e) (ok : ∀ w ∈ e.fields, ResultWord w) :
    Written g (ref "exit-list") ws := by
  have all_ : ∀ w ∈ e.fields, Written g (ref "exit-item") [w] := fun w mem => .packed (s.result_iff.mpr (ok w mem))
  refine .ref s.rules.exits ?_
  rcases out with ⟨_,rfl⟩ | ⟨_,_,⟨rfl,_⟩ | ⟨full,_,eq⟩⟩
  · exact ((Written.lit "=").seq (Written.many all_)).left.right
  · exact (Written.lit "-").left
  · rw [eq] at all_
    exact (Written.series full all_).right.right

end ViveProofs.CoreSyntax.Ebnf.Ordinary
