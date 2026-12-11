-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Bindings
import ViveProofs.Parser.Family.Lines.Substitution
import ViveProofs.Parser.Family.Projection.Rows
import ViveProofs.Parser.Layout.Template.Reader

/-! A projected table reads literal or named values after
    interpolation of its header. Rejoining placeholder tokens
    preserves their characters and binding preserves LF freedom. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Surface (Token)
open Vive.Surface.Frame (rowTemplate bindAt bindName memberBinding? memberSpelling)
open Vive.Surface.Frame.FamilyDirective (bindToken operands selectionTokens)
open Vive.Surface.Frame.Substitution (text)
open Diagnostics.Substitution (text_eq parts parts_source parts_symbol)
open Parser.Layout.Template (letters preserved)
open Parser.Family.Projection (Selected)

theorem substituted_text (clean : Single s) (scope : Environment env) : Single (text s env) := by
  rw [text_eq]
  have terms : Inserted (parts env s.toList) := by
    intro p mem v eq
    obtain ⟨_,hit,_⟩ := parts_symbol _ _ mem eq
    exact scope _ _ hit
  exact terms.output (by rw [parts_source]; exact clean)

theorem whole {ts : Array Token} (all_ : ∀ x ∈ ts.toList, Single x.text) : Stream {path,tokens:=ts} := by
  constructor
  intro t eq
  change t.tokens = ts at eq
  unfold token
  rw [eq]
  cases hit : ts[t.pos+0]? with
  | some x => exact all_ x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
  | none =>
    change Single ts[ts.size-1]!.text
    by_cases bound : ts.size-1 < ts.size
    · rw [getElem!_pos ts _ bound]; exact all_ _ (Array.mem_toList_iff.mpr (Array.getElem_mem bound))
    · rw [getElem!_neg ts _ bound]; exact (by decide : Single "")

theorem rejoined (scan : Vive.Surface.lexFrame p src n = .ok ts) : ∀ x ∈ (rowTemplate ts).toList, Single x.text := by
  intro x mem lf
  have raw : '\n' ∈ letters (rowTemplate ts).toList := List.mem_flatMap.mpr ⟨x,mem,lf⟩
  rw [preserved] at raw
  obtain ⟨t,idx,bad⟩ := List.mem_flatMap.mp raw
  rcases Grammar.Lexer.lexMixed_member scan idx with done | real
  · rw [done] at bad; exact (by decide : Single "<eof>") bad
  · exact real.line _ bad rfl

theorem boundToken {t : Token} (h : Environment env) (clean : Single t.text) :
    Single (bindToken env ts i t).text := by
  change Single (bindAt env ts i t.text)
  unfold bindAt
  split
  · unfold memberBinding?
    cases hit : env[t.text]? with
    | none => exact clean
    | some v =>
      cases valid : memberSpelling v <;> simp [Option.filter,valid]
      · exact clean
      · exact h _ _ hit
  unfold bindName
  split
  · rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hit : env[t.text]? with
    | none => exact clean
    | some v => exact h _ _ hit
  split
  · exact (clean.takeWhile _).append (substituted_text (clean.drop _) h)
  · exact substituted_text clean h

theorem operand (s : Scanned path line n ts) (h : Environment env)
    (mem : t ∈ operands env (rowTemplate ts) start) : Single t.text := by
  simp only [operands,←Array.mem_toList_iff,Array.toList_mapIdx,Array.toList_extract,
    List.extract_eq_drop_take] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
  have part := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi))
  exact boundToken h (rejoined (scanned_iff.mpr s) _ part)

private theorem supplied {nm : String} (s : Staged.Supply src env nm computed codes) (h : Available src) : Books codes := by
  unfold Staged.Supply at s
  split at s
  · exact h _ s
  · rw [s]
    exact init

private theorem selector (s : Scanned path line n ts) (h : Environment env) (start : Nat) :
    Stream {path,tokens := selectionTokens env (rowTemplate ts) start} := by
  unfold selectionTokens
  split
  · exact whole (rejoined (scanned_iff.mpr s))
  · apply whole
    rw [Array.toList_mapIdx]
    intro x mem
    obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
    have clean := rejoined (scanned_iff.mpr s) _ (List.getElem_mem hi)
    split
    · exact clean
    · exact boundToken h clean

theorem loopValues (h : Staged.Loop books path (rowTemplate ts) env f) (scan : Scanned path line n ts)
    (available : Available books) (bounds : Environment env) : ∀ vs ∈ f.rows.toList, Written vs.toList := by
  obtain ⟨b,t,codes,_,_,⟨_,_,_,head,_⟩,supply,rows,_,rfl⟩ := h
  apply positions b
  rcases rows with limit | ⟨_,lit | ⟨_,same,sel⟩⟩
  · exact counted limit
  · exact literal lit head.fields ⟨(selector scan bounds t.pos).safe⟩
  · cases same; exact byName sel (supplied supply available) head.fields bounds

theorem selected (h : Selected codes path r env f) (books : Books codes) (bounds : Environment env) :
    ∀ vs ∈ f.rows.toList, Written vs.toList := by
  obtain ⟨ts,scan,sel⟩ := h
  apply loopValues sel (scanned_iff.mp scan) _ bounds
  intro cs eq
  cases eq
  exact books

end Projection

end Lines

end ViveProofs.Parser.Family
