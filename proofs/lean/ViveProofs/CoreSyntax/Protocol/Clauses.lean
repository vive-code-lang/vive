-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Segments
import ViveProofs.CoreSyntax.Header.Dispatch
import ViveProofs.CoreSyntax.Protocol.Expansion

/-! A header's clauses are intervals of the original physical
    tokens. A leading equals sign on an exit inherits precisely
    the capability markers in the entry clause. A trailing spawn
    annotation follows the refusal clause. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Signature)
open Vive.Core.IR (CapabilityFrame)
open Ebnf (Segments)

private theorem item (h : Header.EntryItem w role f) : identities [f] = signs [w] := by
  cases h with
  | capability shape =>
    have tag := marker.mpr (show w.toList.head? = some '@' by rw [shape]; rfl)
    simp [identities,signs,matching,tag]
  | group shape =>
    have off : ¬w.startsWith "@" := fun hit => by have m := marker.mp hit; rw [shape] at m; cases m
    simp [identities,signs,matching,off]
  | bare known =>
    have off := (known.unmarked (token := w) (after := []) (by simp)).1
    simp [identities,signs,matching,off]
  | typed src known _ _ =>
    have off := (known.unmarked (src.trans (List.append_assoc ..))).1
    unfold Header.typed
    split <;> simp [identities,signs,matching,off]

private theorem skipped {w : String} (notTag : w.toList.head? ≠ some '@') : signs (w::ws) = signs ws := by
  have off : ¬w.startsWith "@" := fun h => notTag (marker.mp h)
  simp [signs,matching,off]

private theorem incoming_words (h : Header.Entry ws fs) : identities fs = signs ws := by
  have add (f fs) : identities (f::fs) = identities [f] ++ identities fs := by cases f <;> simp [identities]
  have more (w ws) : signs (w::ws) = signs [w] ++ signs ws := by unfold signs matching; exact List.filter_append [w] ws
  have value (ws) : signs ("val"::ws) = signs ws := skipped (by decide)
  induction h with
  | nil => rfl
  | ordinary _ it _ ih => rw [add,more,item it,ih]
  | value _ it _ ih => rw [value,add,more,item it,ih]

private theorem content (h : Header.Contents raw ws) : signs raw = signs ws := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,rfl⟩
  · exact skipped (by decide)
  · rfl

/-- A typed group contributes only storage, even when the type carries
    a borrow origin. A marker at the start of an input still needs `in`. -/
private theorem typed_words (h : Header.TypedEntry mode ws fs) : signs ws = [] := by
  induction h with
  | done => rfl
  | marked key _ ih => cases key <;> rw [skipped (by decide),ih]
  | share _ name _ ih =>
    have off := (name.1.unmarked name.2).1
    simpa [signs,matching,off] using ih
  | typed colon slot sep _ ih =>
    obtain ⟨_,_,_,known,src,_⟩ := Header.typed_source colon slot
    have off := (known.unmarked (src.trans (List.append_assoc ..))).1
    have comma : ¬",".startsWith "@" := fun on => by have hit := marker.mp on; contradiction
    cases sep <;> simpa [signs,matching,Header.comma,off,comma] using ih

private theorem unmarked_join (ws : List String) (no : signs ws = []) :
    (ws.flatMap String.toList).head? ≠ some '@' := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have off : ¬w.startsWith "@" := fun on => by simp [signs,matching,on] at no
    have more : signs ws = [] := by simpa [signs,matching,off] using no
    simp only [List.flatMap_cons]
    cases e : w.toList with
    | nil => exact ih more
    | cons c cs => exact fun mark => off (marker.mpr (by simpa only [e] using mark))

private theorem typed_original (h : Header.GroupedEntry ws fs) : signs ws = [] := by
  have no := typed_words h.slots
  clear h
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons,signs,matching,List.filter_append,List.append_eq_nil_iff] at no
    have off := unmarked_join _ no.1
    rw [Header.Commas.restore] at off
    rw [skipped off,ih no.2]

private theorem entry (h : (c : Segments).Entry args) :
    (∀ f ∈ args, Schemas.Groups.WellFormed f) ∧ identities args = signs c.entry := by
  unfold Segments.Entry at h
  split at h
  · obtain ⟨fs,params,rfl⟩ := h
    constructor
    · intro f mem
      obtain ⟨arg,here,rfl⟩ := List.mem_map.mp mem
      exact Schemas.Groups.valid_typed params.slots arg here
    · rw [typed_original params]
      simp [identities,List.filterMap_map,Function.comp_def]
  · obtain ⟨_,raw,params⟩ := h
    exact ⟨Schemas.Groups.valid_entry params,(incoming_words params).trans (content raw).symm⟩

def exitWords (args ws : List String) :=
  (if ws.head? = some "=" then signs args else []) ++ signs ws

private theorem ends (lex : Lexical s) (input : incoming s = signs args) (h : Header.ExitClause ws e) :
    outgoing s e = exitWords args ws := by
  unfold exitWords
  rw [inherited lex,input]
  rcases h with ⟨yes,rfl⟩ | ⟨no,first,fields⟩
  · rw [skipped (w := "=") (by decide),yes]; rfl
  · rw [no,if_neg first,content fields]; rfl

def Clauses (libs : List Vive.Std.Library) (c : Segments) (g : CapabilityFrame) :=
  Written libs (signs c.entry) g.entry ∧ Written libs (exitWords c.entry c.yes) g.yes ∧
  Written libs (exitWords c.entry (Header.refusal c.no)) g.no

theorem clauses_iff (shape : Segments.Forms c s) : Authority libs s g ↔ Clauses libs c g := by
  obtain ⟨args,yes,no,params,y,n,rfl⟩ := shape
  let f : Signature := {entry := args,ok := yes,err := no,spawn? := Header.authority? c.no}
  obtain ⟨slots,marks⟩ := entry params
  have valid : Lexical f := lexical slots
  have i : incoming f = signs c.entry := (input_identities valid).trans marks
  change Authority libs f g ↔ _
  unfold Authority
  change Written libs (incoming f) g.entry ∧ Written libs (outgoing f yes) g.yes ∧ Written libs (outgoing f no) g.no ↔ _
  rw [i,ends valid i y,ends valid i n]
  rfl

def Lead (ws : List String) (p : Vive.Source.Procedure) :=
  (∃ free, Header.Head ws p.name (Header.modifiers p.cold free)) ∨
  (∃ mode callback effect abi target, p.cold = false ∧
    Header.ForeignHead mode p.name (Header.annotations callback effect abi) ws target) ∨
  (∃ address extent callback, p.cold = false ∧
    ws = ["extern","region","proc",p.name,"=",address,extent] ++ Header.callbackWords callback)

def Preamble (ws : List String) (p : Vive.Source.Procedure) :=
  ∃ bare, Header.Visible ws bare ∧ Lead bare p

private theorem heading (h : Header.ProcedureGrammar ws p) :
    ∃ pre body, ws = pre ++ body ∧ Lead pre p ∧ Header.Frame body p.frame := by
  rcases h with ⟨flag,body,form,frame⟩ | ⟨b,orig,rfl⟩
  · let ms := Header.modifiers p.cold flag
    rcases form with rfl | rfl | rfl
    · exact ⟨["proc",p.name] ++ ms,body,rfl,.inl ⟨flag,.inl rfl⟩,frame⟩
    · exact ⟨["method",p.name] ++ ms,body,rfl,.inl ⟨flag,.inr (.inl rfl)⟩,frame⟩
    · exact ⟨["asm","proc",p.name] ++ ms,body,rfl,.inl ⟨flag,.inr (.inr rfl)⟩,frame⟩
  · cases orig with
    | @region name address extent callback body sig head _ frame =>
      exact ⟨_,body,head,.inr (.inr ⟨address,extent,callback,rfl,rfl⟩),frame⟩
    | @provider mode name callback effect abi body target sig head _ frame =>
      let extra := Header.annotations callback effect abi
      cases head with
      | @external sym =>
        exact ⟨["extern","c"] ++ Header.providerMode mode ++ ["proc",name,"=",sym] ++ extra,body,
          by simp [extra],.inr (.inl ⟨mode,callback,effect,abi,_,rfl,.external⟩),frame⟩
      | @indirect member =>
        exact ⟨["extern","vtable"] ++ Header.providerMode mode ++ ["proc",name,"=",member] ++ extra,body,
          by simp [extra],.inr (.inl ⟨mode,callback,effect,abi,_,rfl,.indirect⟩),frame⟩

theorem source_clauses (h : Header.Declared words p) :
    ∃ pre c, words = pre ++ (c : Segments).words ∧ Preamble pre p ∧ c.canonical ∧ c.Forms p.frame := by
  obtain ⟨_,marks,grammar⟩ := h
  obtain ⟨pre,_,eq,tag,frm⟩ := heading grammar
  obtain ⟨c,ok,slots,body⟩ := Segments.frame_iff.mp frm
  rw [eq,body] at marks
  rcases marks with rfl | rfl | rfl
  · exact ⟨pre,c,rfl,⟨pre,.inl rfl,tag⟩,ok,slots⟩
  · exact ⟨"private" :: pre,c,rfl,⟨pre,.inr (.inl rfl),tag⟩,ok,slots⟩
  · exact ⟨"policy" :: pre,c,rfl,⟨pre,.inr (.inr rfl),tag⟩,ok,slots⟩

end ViveProofs.CoreSyntax.Protocol
