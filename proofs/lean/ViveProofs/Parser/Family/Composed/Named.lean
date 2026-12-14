-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Reader

/-! A selected definition keeps its own physical row numbers, while
    each generated boundary belongs to the invocation. -/
namespace ViveProofs.Parser.Family.Composed
open Vive.Surface.Frame (Codes DeclarationFamily FamilyBody ExpandedRow TemplateScope)
open Vive.Surface.Frame.FamilyOutput (Buffer namedSelection beginFamily)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.FamilyOutput (InstanceScope)

def Copy (path : String) (body : FamilyBody) (env : InstanceScope) (i : Nat) (row : ExpandedRow) :=
  Assembly.Outcome path (body.slot i env.values) body.rows[i]! body.indent (Vive.Surface.Frame.Assembly.bindings body.literal body.indent i env.values) "" (.ok row)

theorem copy_iff {body : FamilyBody} : body.expandRow path i env.values = .ok r ↔ Copy path body env i r := Assembly.expandLine_iff

theorem Copy.origin (h : Copy path body env i r) : r.origin.file = none ∧ r.origin.number = line body i :=
  Assembly.origin (copy_iff.mpr h)

def definition (f : DeclarationFamily) : FamilyBody :=
  ⟨f.firstLine-1,f.firstLine-1+f.body.size,f.indent,f.body,f.literal.forMode false,.pure f.locals.workers⟩

def provider (codes : Codes) (root : String) (fs : TemplateScope) (path : String) (n : Vive.Surface.Frame.FamilyInstance) : Rules where
  writer := {
    codes, root, templates := fs, path, mask := fun _ => false, check := Vive.Surface.Frame.Collection.validate path, instance? := some n
    put := fun _ _ body env i s => do
      let row ← body.expandRow path i env.values
      return s.push (env.record path body.rows[i]! row)}
  accepts b := Collection.Clean b false
  piece _ body env i _ rows := ∃ r, Copy path body env i r ∧ rows = [env.record path body.rows[i]! r]
  check := Collection.validate_iff
  emit := by
    intro _ b env i s t
    constructor
    · intro h
      obtain ⟨row,src,done⟩ := Vive.Core.Result.bind_ok h
      cases done
      exact ⟨_,⟨row,copy_iff.mp src,rfl⟩,Output.flow_iff.mp rfl⟩
    · rintro ⟨_,⟨row,src,rfl⟩,flow⟩
      simp only [copy_iff.mpr src,bind,Except.bind]
      exact congrArg Except.ok (Output.flow_iff.mpr flow)

def Expanded (codes : Codes) (root : String) (fs : TemplateScope) (u : Use) (n : Vive.Surface.Frame.FamilyInstance) (rows : List ExpandedRow) :=
  ∃ body,
    Trace (provider codes root fs u.family.file n) (.rows (definition u.family) (InstanceScope.ofUse u n) 0 none) body ∧
    rows = Output.enclosed n.line u.family body

theorem expanded_iff : namedSelection codes root fs u n s = .ok t ↔
    ∃ rows, Expanded codes root fs u n rows ∧ Output.Flow s rows t := by
  have eq := Output.enclosed_iff (t := t) (last := Vive.Surface.Frame.FamilyOutput.dedent n.line) (run := perform (provider codes root fs u.family.file n)
    (.rows (definition u.family) (InstanceScope.ofUse u n) 0 none) (s.push (beginFamily n.line u.family))) perform_iff
  simp only [perform,bind_assoc,pure_bind] at eq
  exact eq

end ViveProofs.Parser.Family.Composed
