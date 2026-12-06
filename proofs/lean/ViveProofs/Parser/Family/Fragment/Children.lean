-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Resolve
import ViveProofs.Parser.Family.Output.Row

/-! The pending stack receives a complete instance in source order.
    Each child inherits its caller's active path. A rendering failure
    points to the greatest failing template index. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment
open Output (Each Instance NamedRow named_row)

def under (active : Active) (rows : List ExpandedRow) : List Pending := rows.map (·,active)

private theorem named {u : Use} : u.family.expandRow i u.bindings pad u.keys = .ok row ↔ NamedRow u pad i row := named_row _ _

theorem prepend_iff :
    prepend u pad active n stack = .ok pending ↔
      ∃ rows, Each (NamedRow u pad) 0 n rows ∧ pending = under active rows ++ stack := by
  induction n generalizing stack with
  | zero =>
    constructor
    · intro eq; cases eq; exact ⟨[],.empty,rfl⟩
    · rintro ⟨_,ps,rfl⟩; cases ps; rfl
  | succ n ih =>
    rw [prepend]
    constructor
    · intro read
      obtain ⟨x,hit,rest⟩ := bind_ok read
      obtain ⟨rows,cells,rfl⟩ := ih.mp rest
      exact ⟨rows++[x],cells.snoc (by simpa using named.mp hit),by simp [under]⟩
    · rintro ⟨rows,cells,eq⟩
      obtain ⟨pre,x,rfl,typed,last⟩ := cells.last
      rw [Nat.zero_add] at last
      rw [named.mpr last]
      exact ih.mpr ⟨pre,typed,by simpa [under] using eq⟩

def Issue (u : Use) (pad : String) (j : Nat) (msg : String) :=
  let d := u.family
  Assembly.Outcome d.file (Collection.site d j u.keys) d.body[j]! d.indent (Vive.Surface.Frame.Assembly.bindings d.literal d.indent j u.bindings) pad (.error msg)

theorem issue_iff {u : Use} : u.family.expandRow i u.bindings pad u.keys = .error msg ↔ Issue u pad i msg :=
  Assembly.expandLine_iff

def Failed (u : Use) (pad : String) (n : Nat) (msg : String) :=
  ∃ j, j < n ∧ Issue u pad j msg ∧ ∀ k, j < k → k < n → ∃ x, NamedRow u pad k x

theorem failed_iff : prepend u pad active n stack = .error msg ↔ Failed u pad n msg := by
  induction n generalizing stack with
  | zero => simp [prepend,Failed]
  | succ n ih =>
    rw [prepend]
    constructor
    · intro bad
      cases read : u.family.expandRow n u.bindings pad u.keys with
      | error e =>
        rw [read] at bad; cases bad
        exact ⟨n,by omega,issue_iff.mp read,by intros; omega⟩
      | ok row =>
        rw [read] at bad
        obtain ⟨j,lo,failed,later⟩ := ih.mp bad
        refine ⟨j,by omega,failed,?_⟩
        intro k after_ hi
        by_cases same : k = n
        · subst k; exact ⟨row,named.mp read⟩
        · exact later k after_ (by omega)
    · rintro ⟨j,lo,hit,later⟩
      by_cases same : j = n
      · subst j; rw [issue_iff.mpr hit]; rfl
      · obtain ⟨row,pass⟩ := later n (by omega) (by omega)
        rw [named.mpr pass]
        exact ih.mpr ⟨j,by omega,hit,fun k h lt => later k h (by omega)⟩

def SuppliedRows (u : Use) (site : ExpandedRow) (kids : List ExpandedRow) :=
  ∃ rows, Output.Instance u (indentation site) rows ∧ kids = initializers u site ++ rows

theorem suppliedRows_iff : inserted u site active stack = .ok pending ↔
    ∃ kids, SuppliedRows u site kids ∧ pending = under active kids ++ stack := by
  unfold inserted
  constructor
  · intro ok
    obtain ⟨_,read,eq⟩ := bind_ok ok
    obtain ⟨rows,vals,rfl⟩ := prepend_iff.mp read
    exact ⟨_,⟨rows,vals,rfl⟩,by simpa [under] using (Except.ok.inj eq).symm⟩
  · rintro ⟨_,⟨rows,vals,rfl⟩,rfl⟩
    rw [prepend_iff.mpr ⟨rows,vals,rfl⟩]
    simp [under,bind,Except.bind,pure,Except.pure]

theorem suppliedFailed_iff : inserted u site active stack = .error msg ↔ Failed u (indentation site) u.family.body.size msg := by
  rw [←failed_iff (stack:=stack) (active:=active)]
  unfold inserted
  cases prepend u (indentation site) active u.family.body.size stack <;> simp [bind,Except.bind,pure,Except.pure]

theorem SuppliedRows.unique (a : SuppliedRows u site xs) (b : SuppliedRows u site ys) : xs = ys := by
  obtain ⟨_,h,rfl⟩ := a
  obtain ⟨_,k,rfl⟩ := b
  rw [h.unique k (Output.Reader.unique Output.named_row)]

end Fragment

end ViveProofs.Parser.Family
