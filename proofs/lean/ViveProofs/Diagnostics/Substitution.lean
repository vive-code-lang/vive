-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Substitution.Columns
import Vive.Surface.Frame.Family.Render

/-! VC-018. Instantiating a declaration family or a nested statement
    fragment emits a row with a sparse location map. Identify the
    authored span behind any column, including substituted names. -/
namespace ViveProofs.Diagnostics.Substitution
open Vive.Surface.Frame ViveProofs.Text
open Vive.Surface.Frame.Substitution (Bindings instantiate)

def body (env : Bindings) (xs : Chars) (seed : RowOrigin) (digits := false) :=
  if env.isEmpty then [Segment.mk xs none]
  else
    let start := Vive.Surface.Frame.Substitution.introduction seed (String.mk xs)
    Segment.mk (xs.take start.1) none :: parts env (xs.drop start.1) start.2 seed.fragment seed.role.label? digits

def plan (text : String) (indent : Nat) (env : Bindings) (pad : String) (seed : RowOrigin) (digits := false) :=
  Segment.mk (text.data.take indent) (some pad) :: body env (text.data.drop indent) seed digits

theorem originals (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (plan text indent env pad seed digits).flatMap Segment.original = text.data := by
  simp only [plan,body,List.flatMap_cons]
  split <;> simp [parts_source,-List.drop_drop]

theorem binding (member : seg ∈ body env text seed digits) (inserted : seg.value? = some v) :
    ∃ raw context, Replaced env seg.original raw ∧ v = displayed digits context raw := by
  unfold body at member
  split at member
  · simp at member
    subst seg
    contradiction
  · rcases List.mem_cons.mp member with rfl|later
    · contradiction
    · exact parts_symbol _ _ later inserted

open Vive.Surface Vive.Surface.Frame.Substitution in
/-- A field or code selector protects the literal name across any
    intervening rows with no visible tokens. -/
theorem continued_member {rows : Array String} {i j : Nat}
    (read : lex "" rows[i]! 1 = .ok ts) (last : ts.pop.back? = some t)
    (member : t.text = "." ∨ t.text = "::") (lt : i < j)
    (blank : ∀ k, i < k → k < j → ∃ xs, lex "" rows[k]! 1 = .ok xs ∧ xs.pop.back? = none)
    (literal : ¬(locals : Option LocalRow).any (·.supplied remaining)) :
    let q := Qualifier.previous (previousToken? rows j)
    q.binding? env name label_ joins locals remaining = none := by
  have found : previousToken? rows j = some (i,t) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [previousToken?]
      by_cases eq : i = j
      · subst j
        rw [read]
        simp [last]
      · obtain ⟨xs,scan,empty⟩ := blank j (by omega) (by omega)
        rw [scan]
        simp only [empty]
        exact ih (by omega) (fun k lo hi => blank k lo (by omega))
  rcases member with h | h <;> simp [found,Qualifier.previous,h,Qualifier.binding?,literal]

/-- Evaluate the actual expansion as a series of literal copies or
    substitutions. The first span accounts for changing the indentation. -/
theorem instantiate_eq (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    instantiate seed text indent env pad digits = (plan text indent env pad seed digits).foldl emit ⟨"",seed⟩ := by
  have rest : text.drop indent = String.mk (text.data.drop indent) := String.ext (drop_eq text indent)
  have removed : text.length - (text.drop indent).length = (text.data.take indent).length := by
    change text.data.length - (text.drop indent).data.length = _
    rw [drop_eq,List.length_drop,List.length_take]
    omega
  simp only [instantiate,removed,plan,body,List.foldl_cons]
  rw [rest]
  split
  · rfl
  · exact scan_from _ _ _ _

theorem output (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (instantiate seed text indent env pad digits).text.data = (plan text indent env pad seed digits).flatMap Segment.output := by
  simp [instantiate_eq,fold_text]

theorem origin (seed : RowOrigin) (text : String) (indent : Nat) (env : Bindings) (pad : String) :
    (instantiate seed text indent env pad digits).origin.file = seed.file ∧
    (instantiate seed text indent env pad digits).origin.number = seed.number := by
  rw [instantiate_eq]
  exact fold_file _ _

/-- Columns inside an inserted value point to the start of its bound
    token. Other columns keep their position within the literal span. -/
theorem span (clean : seed.changes = []) (at_ : plan text indent env pad seed digits = before ++ seg::later)
    (bound : pos < seg.output.length) :
    (instantiate seed text indent env pad digits).origin.column ((before.flatMap Segment.output).length + pos + 1) =
      (before.flatMap Segment.original).length + (if seg.value?.isSome then 0 else pos) + 1 := by
  rw [instantiate_eq,fold_column,at_,inside _ _ _ _ bound]
  simp [RowOrigin.column,clean]

/-- End-of-line and later sentinel offsets retain their distance from
    the end of the authored line. -/
theorem lineEnd (clean : seed.changes = []) (past : Nat) :
    let row := instantiate seed text indent env pad digits
    row.origin.column (row.text.length + past + 1) = text.length + past + 1 := by
  dsimp only
  have length : (instantiate seed text indent env pad digits).text.length =
      ((plan text indent env pad seed digits).flatMap Segment.output).length := congrArg List.length (output ..)
  rw [length,instantiate_eq,fold_column,after,originals]
  simp [RowOrigin.column,clean,String.length]

private theorem split_at (xs : List Segment) (pos : Nat) (inRow : pos < (xs.flatMap Segment.output).length) :
    ∃ before seg later k, xs = before ++ seg :: later ∧ k < seg.output.length ∧
      pos = (before.flatMap Segment.output).length + k := by
  induction xs generalizing pos with
  | nil => simp at inRow
  | cons h t ih =>
    by_cases hit : pos < h.output.length
    · exact ⟨[],h,t,pos,rfl,hit,by simp⟩
    have rest : pos - h.output.length < (t.flatMap Segment.output).length := by
      simp only [List.flatMap_cons,List.length_append] at inRow
      omega
    obtain ⟨before,seg,later,k,decomp,inside,offset⟩ := ih _ rest
    exact ⟨h::before,seg,later,k,by simp only [List.cons_append,decomp],inside,by simp only [List.flatMap_cons,List.length_append]; omega⟩

/-- Each emitted character belongs to an identifiable token of the
    authored row. Give the full source/target partition and its exact
    reported column. The initial segment accounts for indentation. -/
theorem situated (clean : seed.changes = [])
    (inRow : pos < (instantiate seed text indent env pad digits).text.length) :
    ∃ before seg later k, plan text indent env pad seed digits = before ++ seg :: later ∧ k < seg.output.length ∧
      pos = (before.flatMap Segment.output).length + k ∧
      text.data = before.flatMap Segment.original ++ seg.original ++ later.flatMap Segment.original ∧
      (instantiate seed text indent env pad digits).origin.column (pos+1) =
        (before.flatMap Segment.original).length + (if seg.value?.isSome then 0 else k) + 1 := by
  change pos < (instantiate seed text indent env pad digits).text.data.length at inRow
  rw [output] at inRow
  obtain ⟨before,seg,later,k,decomp,inside,eq⟩ := split_at _ _ inRow
  refine ⟨before,seg,later,k,decomp,inside,eq,?_,?_⟩
  · rw [←originals (digits:=digits) (seed:=seed) text indent env pad,decomp]; simp
  · rw [eq]; exact span clean decomp inside

theorem family (d : DeclarationFamily) (j : Nat) (env : Bindings) (pad : String) :
    (d.row j env pad).origin.file = some d.file ∧ (d.row j env pad).origin.number = d.firstLine + j := by
  unfold DeclarationFamily.row
  exact origin {number := d.firstLine+j,file := some d.file,role := d.rowRole j} d.body[j]! _ env pad

end ViveProofs.Diagnostics.Substitution
