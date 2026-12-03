-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.State
import ViveProofs.Text.Prefix

/-! Each prefixed marker occurs at most once and requires the
    corresponding import. Extraction preserves all other words
    in order, including their exact suffixes. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax (extract)
open Header (bind_iff)

def matching (p : String) (ws : List String) := ws.filter (·.startsWith p)
def rest (p : String) (ws : List String) := ws.filter (!·.startsWith p)
def Outside (p : String) (ws : List String) := ∀ w ∈ ws, w.startsWith p = false

def Picks (p : String) (ws : List String) (state : Option String) := matching p ws = tagged p state

theorem tagged_start (p s : String) : (p ++ s).startsWith p := (Text.startsWith_iff ..).mpr ⟨_,String.data_append ..⟩

theorem drop (p s : String) : (p ++ s).drop p.length = s := by
  apply String.ext; simp [Text.drop_eq,String.length]

theorem restore {w : String} (h : w.startsWith p) : p ++ w.drop p.length = w := by
  obtain ⟨s,eq⟩ := (Text.startsWith_iff ..).mp h
  have e : w = p ++ String.mk s := String.ext (by simpa using eq)
  rw [e,drop]

private theorem present {x : Unit} : Library.requireImport lib imports = .ok x ↔ lib ∈ imports := import_iff

theorem extract_iff : extract imports lib tag words = .ok (ws,state) ↔
    Picks tag words state ∧ ws = rest tag words ∧ need imports lib state := by
  unfold extract
  rw [List.partition_eq_filter_filter]
  unfold Picks
  change (match matching tag words with
    | [] => pure (rest tag words,none)
    | [one] => do lib.requireImport imports; pure (rest tag words,some (one.drop tag.length))
    | _ => _) = _ ↔ _
  cases m : matching tag words with
  | nil => cases state <;> simp [tagged,need,pure,Except.pure,eq_comm]
  | cons w more =>
    cases more with
    | nil =>
      have source : w.startsWith tag := (List.mem_filter.mp (show w ∈ matching tag words by simp [m])).2
      have same (s) : w.drop tag.length = s ↔ w = tag ++ s :=
        ⟨fun e => e ▸ (restore source).symm,fun e => by rw [e,drop]⟩
      cases state <;> simp [bind_iff,present,tagged,need,same,pure,Except.pure]
      simp only [eq_comm,and_assoc,and_left_comm,and_comm]
    | cons y ys => cases state <;> simp [tagged]

theorem unmarked : Outside p (rest p words) := by
  intro w mem
  simpa using (List.mem_filter.mp mem).2

theorem assemble (ok : extract imports lib p words = .ok (other,state)) :
    words.Perm (other ++ tagged p state) ∧ need imports lib state := by
  obtain ⟨values,rfl,needed⟩ := extract_iff.mp ok
  rw [←values]
  exact ⟨(List.filter_append_perm (fun w : String => w.startsWith p) words).symm.trans List.perm_append_comm,needed⟩

private theorem filters (away : Outside p xs) (state : Option String) :
    matching p (xs ++ tagged p state) = tagged p state ∧ rest p (xs ++ tagged p state) = xs := by
  have no : matching p xs = [] := List.filter_eq_nil_iff.mpr (by simpa [Outside] using away)
  have all : rest p xs = xs := List.filter_eq_self.mpr (by simpa [Outside] using away)
  unfold matching at no
  unfold rest at all
  cases state <;> simp [matching,rest,tagged,tagged_start,no,all]

theorem detach {words : List String} (original : words.Perm (xs ++ tagged p state)) (away : Outside p xs) (required : need imports lib state) :
    ∃ ys, extract imports lib p words = .ok (ys,state) ∧ ys.Perm xs := by
  have part : (matching p words).Perm (matching p (xs ++ tagged p state)) := original.filter _
  have others : (rest p words).Perm (rest p (xs ++ tagged p state)) := original.filter _
  rw [(filters away state).1] at part
  rw [(filters away state).2] at others
  exact ⟨_,extract_iff.mpr ⟨by cases state <;> simpa [Picks,tagged] using part,rfl,required⟩,others⟩

end ViveProofs.CoreSyntax.Protocol

