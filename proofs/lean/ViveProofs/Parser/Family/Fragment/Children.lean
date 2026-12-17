-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Invocation
import ViveProofs.Parser.Family.Fragment.Resolve
import ViveProofs.Parser.Family.Assembly.Stage

/-! The pending stack receives a complete instance in source order.
    Each child inherits its caller's active path. A rendering failure
    points to the greatest failing template index. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

namespace Fragment
open Output (Each NamedRow named_row)

def under (active : Active) (rows : List ExpandedRow) : List FamilyFragment.Pending := rows.map (·,active)

def Plain (u : Use) (pad : String) (i : Nat) := NamedRow (u.atLine i) pad none i

private theorem named {u : Use} : u.family.expandRow i (u.atLine i).bindings pad (u.atLine i).keys u.privateRoots = .ok row ↔ Plain u pad i row := named_row (use := u.atLine i) _ _

theorem prepend_iff :
    prepend u pad n stack = .ok pending ↔
      ∃ rows, Each (Plain u pad) 0 n rows ∧ pending = rows ++ stack := by
  induction n generalizing stack with
  | zero =>
    constructor
    · intro eq; cases eq; exact ⟨[],.empty,rfl⟩
    · rintro ⟨_,ps,rfl⟩; cases ps; rfl
  | succ n ih =>
    rw [prepend,prepend.rows]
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
  let u := u.atLine j
  let d := u.family
  Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody d.body j u.bindings) d.file (Collection.callSite d j u.keys u.bindings u.privateRoots) d.body[j]! d.indent (Vive.Surface.Frame.Assembly.bindings d.literal d.indent j u.bindings) pad (.error msg)

theorem issue_iff {u : Use} : u.family.expandRow i (u.atLine i).bindings pad (u.atLine i).keys u.privateRoots = .error msg ↔ Issue u pad i msg :=
  Assembly.issued_iff

def Failed (u : Use) (pad : String) (n : Nat) (msg : String) :=
  ∃ j, j < n ∧ Issue u pad j msg ∧ ∀ k, j < k → k < n → ∃ x, Plain u pad k x

theorem failed_iff : prepend u pad n stack = .error msg ↔ Failed u pad n msg := by
  induction n generalizing stack with
  | zero => simp [prepend,prepend.rows,Failed]
  | succ n ih =>
    rw [prepend,prepend.rows]
    constructor
    · intro bad
      cases read : u.family.expandRow n (u.atLine n).bindings pad (u.atLine n).keys u.privateRoots with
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


def Provided (u : Use) (pad : String) (rows : List ExpandedRow) :=
  if u.family.assembly then Staged.Output u pad rows else Each (Plain u pad) 0 u.family.body.size rows

def ProvisionFailed (u : Use) (pad msg : String) :=
  if u.family.assembly then Staged.Rejection u pad msg else Failed u pad u.family.body.size msg

theorem Provided.unique (a : Provided u pad rs) (b : Provided u pad ss) : rs = ss := by
  unfold Provided at a b
  split at a <;> simp_all only [if_pos,if_neg]
  · exact Except.ok.inj ((Staged.render_iff.mpr a).symm.trans (Staged.render_iff.mpr b))
  · exact a.unique b (fun i => Output.Reader.unique (Output.named_row (use := u.atLine i)) i)

/-- The output index locates its row in the expansion, and the slot
    locates the authored row inside the provider. -/
inductive Assigned (u : Use) (pad : String) (index : Nat) : Nat → ExpandedRow → Prop
  | direct (plain : ¬u.family.assembly) (row : Plain u pad index r) : Assigned u pad index index r
  | chosen {pick : FamilyAssembly.Pick u} (asm_ : u.family.assembly) (schedule : Staged.selection u = .ok picks)
      (chosen : picks[index]? = some pick) (row : Staged.Emits pick pad (.ok r)) :
      Assigned u pad index pick.slot.val r

theorem Assigned.origin (h : Assigned u pad j slot r) :
    r.origin.file = some u.family.file ∧ r.origin.number = u.family.firstLine+slot := by
  cases h with
  | direct _ row => exact Output.NamedRow.origin (use := u.atLine j) row
  | chosen _ _ _ row => exact row.origin

theorem Provided.member {j : Nat} (h : Provided u pad kids) (at_ : kids[j]? = some r) :
    ∃ slot, slot < u.family.body.size ∧ Assigned u pad j slot r := by
  unfold Provided at h
  split at h
  · rename_i asm_
    obtain ⟨ps,run,body⟩ := h
    obtain ⟨p,at_,line⟩ := body.member at_
    exact ⟨_,p.slot.isLt,.chosen asm_ run at_ line⟩
  · rename_i plain
    obtain ⟨live,row⟩ := h.member at_
    rw [Nat.zero_add] at row
    exact ⟨j,live,.direct plain row⟩

def SuppliedRows (u : Use) (site : ExpandedRow) (active : Active) (kids : List ExpandedRow) :=
  ∃ rows, Provided u (indentation site) rows ∧
    kids = initializers u site ++ Invocation.grouped u.family.file
      (if active.statements then issuedRows active rows else projectInputs u rows active) (fun _ => false)

private theorem provided_iff {u : Use} :
    (if u.family.assembly then FamilyAssembly.render u pad else prepend u pad u.family.body.size []) = .ok rows ↔
      Provided u pad rows := by
  unfold Provided
  split
  · exact Staged.render_iff
  · simp [prepend_iff]

theorem suppliedRows_iff : inserted u site active stack = .ok pending ↔
    ∃ kids, SuppliedRows u site active kids ∧ pending = under active kids ++ stack := by
  have grouped (r : Except String (List ExpandedRow)) (body : List ExpandedRow → List ExpandedRow) :
      (r >>= fun rows => pure (under active (body rows) ++ stack)) = .ok pending ↔
        ∃ kids, (∃ rows, r = .ok rows ∧ kids = body rows) ∧ pending = under active kids ++ stack := by
    cases r <;> simp [bind,Except.bind,pure,Except.pure,eq_comm]
  simp only [inserted,SuppliedRows,←provided_iff]
  split <;> exact grouped _ (fun rows => initializers u site ++ Invocation.grouped u.family.file
    (if active.statements then issuedRows active rows else projectInputs u rows active) (fun _ => false))

theorem suppliedFailed_iff : inserted u site active stack = .error msg ↔ ProvisionFailed u (indentation site) msg := by
  unfold inserted ProvisionFailed
  dsimp only
  split
  · rw [←Staged.rejected_iff]
    cases FamilyAssembly.render u (indentation site) <;> simp [bind,Except.bind,pure,Except.pure]
  · rw [←failed_iff (stack:=[])]
    cases prepend u (indentation site) u.family.body.size [] <;> simp [bind,Except.bind,pure,Except.pure]

theorem SuppliedRows.unique (a : SuppliedRows u site active xs) (b : SuppliedRows u site active ys) : xs = ys := by
  obtain ⟨_,h,rfl⟩ := a
  obtain ⟨_,k,rfl⟩ := b
  rw [h.unique k]

end Fragment

end ViveProofs.Parser.Family
