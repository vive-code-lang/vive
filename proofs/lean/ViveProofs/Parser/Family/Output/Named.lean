-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Row

/-! A named instance starts in the definition's arithmetic state.
    Each copied row retains its own source site. Mode switches at
    entry or return identify the invocation that inserted them. -/
namespace ViveProofs.Parser.Family
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.FamilyOutput (Buffer named marker copy)

namespace Output

def marks (line : Nat) (before_ next_ : ArithmeticMode) := if before_ == next_ then [] else [marker line next_]

theorem switch_mode (s : Buffer) (line : Nat) (mode) : (s.selectMode line mode).arithmetic = mode := by
  unfold Buffer.selectMode
  split
  next eq => exact beq_iff_eq.mp eq
  next => rfl

theorem switch_flow (s : Buffer) (line : Nat) (mode) : Flow s (marks line s.arithmetic mode) (s.selectMode line mode) := by
  rw [←flow_iff,marks,Buffer.selectMode]
  split
  · rfl
  · simp [Buffer.add,marker,Mode.marker]

def enclosed (line : Nat) (prior from_ final after_ : ArithmeticMode) (body : List ExpandedRow) :=
  (marks line prior from_ ++ body) ++ marks line final after_

def Named (u : Use) (line : Nat) (prior : ArithmeticMode) (rows : List ExpandedRow) :=
  ∃ body final, Instance u "" body ∧ current u.initialMode body final ∧
    rows = enclosed line prior u.initialMode final (u.after?.getD prior) body

private theorem instance_iff {u : Use} :
    copy (fun i => u.family.expandRow i u.bindings "" u.keys u.privateRoots) 0 u.family.body.size s = .ok t ↔ ∃ body, Instance u "" body ∧ Flow s body t :=
  copy_iff named_row

/-- Both flat copies and loop expansion run in the definition's mode,
    then select the caller's requested mode at the invocation site. -/
theorem enclosed_iff {s : Buffer} {run : Except String Buffer} {made : List ExpandedRow → Prop}
    (read : ∀ {mid}, run = .ok mid ↔ ∃ body, made body ∧ Flow (s.selectMode line first) body mid) :
    (run >>= fun mid => pure (mid.selectMode line after_)) = .ok t ↔
      ∃ rows, (∃ body final, made body ∧ current first body final ∧
        rows = enclosed line s.arithmetic first final after_ body) ∧ Flow s rows t := by
  let base := s.selectMode line first
  have open_ := switch_flow s line first
  have mode : base.arithmetic = first := switch_mode ..
  constructor
  · intro got
    obtain ⟨mid,one,close⟩ := Vive.Core.Result.bind_ok got
    obtain ⟨body,rows,flow⟩ := read.mp one
    have effect : current base.arithmetic body mid.arithmetic := flow.2
    rw [mode] at effect
    cases close
    exact ⟨_,⟨body,_,rows,effect,rfl⟩,(open_.append flow).append (switch_flow mid line after_)⟩
  · rintro ⟨_,⟨body,m,rows,effect,rfl⟩,done⟩
    let mid := body.foldl Buffer.add base
    have flow : Flow base body mid := flow_iff.mp rfl
    rw [←mode] at effect
    have eq := current_unique flow.2 effect
    subst m
    have close := (open_.append flow).append (switch_flow mid line after_)
    rw [read.mpr ⟨body,rows,flow⟩,←close.unique done]; rfl

theorem named_iff : named u line s = .ok t ↔ ∃ rows, Named u line s.arithmetic rows ∧ Flow s rows t :=
  enclosed_iff instance_iff

theorem caller_mode (h : named u line s = .ok t) : t.arithmetic = u.after?.getD s.arithmetic := by
  obtain ⟨mid,_,eq⟩ := Vive.Core.Result.bind_ok h
  cases eq
  exact switch_mode mid line _

theorem Named.caller_mode (h : Named u line prior rows) : current prior rows (u.after?.getD prior) := by
  let s : Buffer := {arithmetic:=prior}
  let t := rows.foldl Buffer.add s
  have flow : Flow s rows t := flow_iff.mp rfl
  have ok := named_iff.mpr ⟨rows,h,flow⟩
  have cur := flow.2
  rw [Output.caller_mode ok] at cur
  exact cur

end Output

end ViveProofs.Parser.Family
