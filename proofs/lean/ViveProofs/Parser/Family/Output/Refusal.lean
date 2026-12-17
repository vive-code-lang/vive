-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Index

/-! Failure during emission identifies the original file, template
    row and offending column. The preceding copies and the earlier
    members of this copy rendered successfully. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock DeclarationFamily)
open Vive.Surface.Frame.FamilyOutput (selected named copy beginFamily)
open Vive.Surface.Frame.Substitution (environment)
open Assembly (Refused)

namespace Output

theorem named_failure (bad : named use site base = .error err) :
    ∃ rows, ∃ h : rows.length < use.family.body.size, Each (NamedRow use "" (some site)) 0 rows.length rows ∧
      Refused use.family.file (use.family.firstLine+rows.length) (Vive.Surface.Frame.Assembly.bindings use.family.literal use.family.indent rows.length use.bindings) use.family.body[rows.length].toList err := by
  let f := use.family
  let emit := copy (fun j => f.expandRow j use.bindings "" use.keys use.privateRoots (some site)) 0 f.body.size (base.push (beginFamily site.line f))
  change (emit >>= _) = .error err at bad
  cases h : emit with
  | ok => rw [h] at bad; cases bad
  | error msg =>
    rw [h] at bad; cases bad
    obtain ⟨rows,live,each,issue⟩ := copy_error named_row h
    rw [Nat.zero_add,DeclarationFamily.expandRow,getElem!_pos use.family.body rows.length live] at issue
    have witness := Assembly.refused issue
    exact ⟨rows,live,each,witness⟩

def Failed (file : String) (b : StaticBlock) (values : List (Array String)) (err : String) :=
  ∃ pre v tail earlier rows, values = pre ++ v :: tail ∧ Copies file b pre earlier ∧
    Each (SelectedRow file b v) 0 rows.length rows ∧ ∃ h : rows.length < b.body.rows.size,
    Refused file (b.body.first+rows.length+1) (Vive.Surface.Frame.Assembly.bindings b.body.literal b.body.indent rows.length (environment b.family.names v)) b.body.rows[rows.length].toList err

private theorem failure (bad : List.foldlM (emitOne file b) base values = .error err) : Failed file b values err := by
  induction values generalizing base with
  | nil => cases bad
  | cons v vs ih =>
    rw [List.foldlM_cons] at bad
    cases got : emitOne file b base v with
    | error msg =>
      rw [got] at bad; cases bad
      have bad : render file b base v = .error err := by
        unfold emitOne at got
        cases e : render file b base v <;> rw [e] at got <;> cases got; rfl
      obtain ⟨rows,live,ps,issue⟩ := copy_error selected_row bad
      rw [Nat.zero_add,Vive.Surface.Frame.FamilyBody.expandRow,getElem!_pos b.body.rows rows.length live] at issue
      have witness := Assembly.refused issue
      exact ⟨[],v,vs,[],rows,rfl,.empty,ps,live,witness⟩
    | ok mid =>
      rw [got] at bad
      obtain ⟨added,items,_⟩ := one_iff.mp got
      obtain ⟨pre,w,tail,earlier,rows,eq,completed,failed⟩ := ih bad
      exact ⟨v::pre,w,tail,added++earlier,rows,by rw [eq]; rfl,.next items completed,failed⟩

theorem selected_failure (bad : selected file b base = .error err) : Failed file b b.family.rows.toList err := by
  unfold selected at bad; rw [←Array.foldlM_toList] at bad
  exact failure bad

end Output

end ViveProofs.Parser.Family
