-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Packed
import ViveProofs.Text.Suffix
import ViveProofs.Text.Split

/-! A projected byte argument occupies one physical word. Its
    brackets and comma delimit the owning slot, start and count. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall

structure Window where
  owner : String
  start : String
  count : String
  deriving Repr, DecidableEq

namespace Window

def parts (w : Window) := [w.owner,"[",w.start,",",w.count,"]"]

def parse (word : String) : Option Window :=
  match word.splitOn "[" with
  | [base,range] => if range.endsWith "]" then
      match (range.dropRight 1).splitOn "," with
      | [a,b] => some ⟨base,a,b⟩
      | _ => none
    else none
  | _ => none

def Spelled (word : String) (w : Window) :=
  word = pack w.parts ∧ '[' ∉ w.owner.toList ∧ '[' ∉ w.start.toList ∧ '[' ∉ w.count.toList ∧
    ',' ∉ w.start.toList ∧ ',' ∉ w.count.toList

private theorem printed (w : Window) :
    (pack w.parts).toList = w.owner.toList ++ '[' :: (w.start.toList ++ ',' :: (w.count.toList ++ [']'])) := by
  simp [pack,parts,String.toList]

theorem parse_iff : parse word = some w ↔ Spelled word w := by
  constructor
  · intro read
    unfold parse at read
    split at read <;> try contradiction
    rename_i base range fields
    split at read <;> try contradiction
    rename_i close
    split at read <;> try contradiction
    rename_i a b args
    cases Option.some.inj read
    obtain ⟨head,ho,hr⟩ := (Text.splitOn_two word '[').mp fields
    obtain ⟨args,ha,hb⟩ := (Text.splitOn_two _ ',').mp args
    have tail_ : range.toList = (range.dropRight 1).toList ++ [']'] := (Text.endsWith_dropRight _ _).mp close
    rw [args] at tail_
    rw [tail_] at head hr
    simp at hr
    refine ⟨?_,ho,hr.1,hr.2,ha,hb⟩
    apply String.ext
    change word.toList = (pack (Window.mk base a b).parts).toList
    rw [printed,head]
    simp
  · rintro ⟨rfl,ho,ha,hb,a,b⟩
    let args := w.start.toList ++ ',' :: w.count.toList
    let range := String.mk (args ++ [']'])
    have e : range.toList = args ++ [']'] := rfl
    have close : range.endsWith "]" := (Text.endsWith_iff ..).mpr ⟨args,e⟩
    have stop : range.dropRight 1 = String.mk args := Text.dropRight_of_append e
    have src : (pack w.parts).splitOn "[" = [w.owner,range] := by
      apply (Text.splitOn_two _ '[').mpr
      rw [printed,e]
      simp [args]
      exact ⟨ho,ha,hb⟩
    have payload : (range.dropRight 1).splitOn "," = [w.start,w.count] := by
      apply (Text.splitOn_two _ ',').mpr
      exact ⟨by rw [stop]; rfl,a,b⟩
    simp [parse,src,close,payload]

end Window

end ViveProofs.CoreSyntax.Ebnf.StorageCall
