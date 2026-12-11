-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Items

/-! Each written group in a parenthesized header ends in a typed
    name. Keep the original word boundaries and vacancy suffixes. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Grammar (Rules)
open Grammar.Rule (literal ref many)

private theorem punctuation (flag : Bool) (text : String) :
    Packed g (.optional (literal text)) (if flag then text else "") := by
  cases flag
  · exact Packed.absent
  · exact (Packed.lit text).present

private theorem earlier (slot : Header.SlotName w n v) : Packed g prefixName w := by
  have spelling : w = n ++ (if v then "?" else "") := by
    apply String.ext
    cases v <;> simpa [Header.vacancy] using slot.2
  rw [spelling]
  exact (Packed.name slot.1).seq (punctuation v "?")

private theorem last (colon : ':' ∈ w.toList) (slot : Header.EntryItem (Header.withoutComma w) role (.slot f))
    (ok : Allowed (.slot f)) : Packed g typedName w := by
  obtain ⟨n,t,v,known,src,eq⟩ := Header.typed_source colon slot
  have ty := declared (eq ▸ ok)
  have printed : Header.withoutComma w = n ++ (if v then "?" else "") ++ ":" ++ t := by
    apply String.ext
    cases v <;> simpa [Header.vacancy] using src
  rw [Header.withoutComma_append w,printed]
  simp only [String.append_assoc]
  exact (Packed.name known).seq ((punctuation v "?").seq
    ((Packed.lit ":").seq ((typed_iff.mpr ty).seq (punctuation _ ","))))

private def Groups (g : Rules) := Written g (many (ref "typed-slot-group"))

private def Pending (g : Rules) (ws : List String) := ∃ names w rest,
  ws = names ++ w :: rest ∧ Written g (many prefixName) names ∧ Packed g typedName w ∧ Groups g rest

private theorem Pending.finish (h : Pending g ws) (link : Syntax g) (val : Bool) :
    Groups g (passing val ++ ws) := by
  obtain ⟨names,w,rest,rfl,first,final,more⟩ := h
  have grp := (Written.flag "val" val).seq (first.seq (Written.whole final))
  have all := (Written.ref link.rules.slotGroup grp).more more
  simpa [Groups,passing] using all

private theorem Pending.share (h : Pending g ws) (slot : Header.SlotName w n vacant) : Pending g (w :: ws) := by
  obtain ⟨names,final,rest,rfl,first,item,more⟩ := h
  exact ⟨w :: names,final,rest,rfl,(Written.whole (earlier slot)).more first,item,more⟩

private def Follows (g : Rules) (pending : Option Bool) (ws : List String) :=
  if pending.isSome then Pending g ws else Groups g ws

private theorem Pending.follows (s : Syntax g) (p : Pending g ws) (mode : Option Bool) : Follows g mode ws := by
  cases mode
  · exact p.finish s false
  · exact p

private theorem groups (link : Syntax g) (h : Header.TypedEntry mode ws fs)
    (ok : ∀ f ∈ fs, Allowed (.slot f)) : Follows g mode ws := by
  induction h with
  | done => exact Written.nil
  | value _ ih => exact Pending.finish (ih ok) link true
  | share _ name _ ih =>
    obtain ⟨_,rest⟩ := List.forall_mem_cons.mp ok
    exact Pending.follows link (Pending.share (ih rest) name) _
  | typed colon slot _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    exact Pending.follows link ⟨[],_,_,rfl,Written.nil,last colon slot first,ih rest⟩ _

theorem Syntax.entry (s : Syntax g) (h : (c : Segments).Entry fs) (ok : ∀ f ∈ fs, Allowed f) :
    Written g entryClause c.inputs := by
  unfold Segments.Entry at h
  unfold Segments.inputs
  split at h
  · rename_i typed
    rw [if_pos typed]
    obtain ⟨_,read,rfl⟩ := h
    have body : Groups g c.entry := groups s read (fun f mem => ok _ (List.mem_map_of_mem mem))
    exact ((Written.lit "(").seq (body.seq (Written.lit ")"))).right
  · rename_i typed
    rw [if_neg typed]
    exact ((Written.lit "in").seq (s.inputs h ok)).left

end ViveProofs.CoreSyntax.Ebnf.Ordinary
