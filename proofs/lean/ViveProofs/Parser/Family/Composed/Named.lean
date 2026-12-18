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
  Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody body.rows i) path (body.slot i env.values) body.rows[i]! body.indent (Vive.Surface.Frame.Assembly.bindings body.literal i env.values) "" (body.workers.get[i]?.bind (·.schema?)) (.ok row)

theorem copy_iff {body : FamilyBody} : body.expandRow path i env.values = .ok r ↔ Copy path body env i r := Assembly.issued_iff

theorem Copy.origin (h : Copy path body env i r) : r.origin.file = none ∧ r.origin.number = line body i :=
  Assembly.Issued.origin h

def Stamped (path : String) (body : FamilyBody) (env : InstanceScope) (i : Nat) (row : ExpandedRow) :=
  ∃ raw, Copy path body env i raw ∧ row = env.record path body.rows[i]! raw

private theorem stamp_iff {body : FamilyBody} {env : InstanceScope} (i : Nat) (row : ExpandedRow) :
    (body.expandRow path i env.values >>= fun r => pure (env.record path body.rows[i]! r)) = .ok row ↔
      Stamped path body env i row := by
  constructor
  · intro read
    obtain ⟨raw,got,done⟩ := Vive.Core.Result.bind_ok read
    exact ⟨raw,copy_iff.mp got,(Except.ok.inj done).symm⟩
  · rintro ⟨raw,got,rfl⟩
    rw [copy_iff.mpr got]
    rfl

/-- Ordinary members come from the template's literal rows. The same
    lookup reader supplies the labels at the bound declaration. -/
theorem catalog {w : Vive.Surface.Frame.FamilyOutput.Writer} (ok : w.catalog body env i stop = .ok out) :
    w.project body env i stop = .ok out ∨
    ∃ header, ∃ members : Buffer, ∃ labels : Array String, Stamped w.path body env i header ∧
      (∀ r ∈ members.toList, ∃ j, i < j ∧ j < stop ∧ Stamped w.path body env j r) ∧
      Vive.Surface.Frame.CodeLookup.expand w.root ((#[header] ++ members).map (·.text)) 0 = .ok labels ∧
      out.toList = (labels.toList.map fun text => w.projected body env i header ⟨text,{number := 1}⟩) ++ members.toList := by
  unfold Vive.Surface.Frame.FamilyOutput.Writer.catalog at ok
  split at ok <;> simp only [pure_bind,bind_pure] at ok
  · obtain ⟨header,title,ok⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨members,rows,ok⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨labels,lookup,ok⟩ := Vive.Core.Result.bind_ok ok
    cases ok
    refine .inr ⟨header,members,labels,(stamp_iff i header).mp title,?_,Vive.Core.Result.of_mapError lookup,by simp⟩
    obtain ⟨_,each,flow⟩ := (Output.copy_iff stamp_iff).mp rows
    intro r hit
    rw [flow] at hit
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨bound,read⟩ := each.member at_
    exact ⟨i+1+k,by omega,by omega,read⟩
  · exact .inl ok

def definition (f : DeclarationFamily) : FamilyBody :=
  ⟨f.firstLine-1,f.firstLine-1+f.body.size,f.indent,f.body,f.literal.forMode false,.pure f.locals.workers⟩

def provider (codes : Codes) (root : String) (path : String) (n : Vive.Surface.Frame.FamilyInstance)
    (entry : String × Nat) : Rules where
  writer := {
    codes, root, path, mask := fun _ => false, check := Vive.Surface.Frame.Collection.validate path, instance? := some n
    put := fun _ _ body env i s => do
      let row ← body.expandRow path i env.values
      return s.push (env.record path body.rows[i]! {row with origin.boundary := .emitted entry})}
  accepts b := Collection.Clean b false
  piece _ body env i _ rows := ∃ r, Copy path body env i r ∧ rows = [env.record path body.rows[i]! {r with origin.boundary := .emitted entry}]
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

def Expanded (codes : Codes) (root : String) (fs : TemplateScope) (raw : Use)
    (n : Vive.Surface.Frame.FamilyInstance) (rows : List ExpandedRow) :=
  ∃ u, raw.resolveInputs fs (.pure (.ok codes)) root n.line = .ok u ∧ ∃ body,
    Trace (provider codes root u.family.file n u.family.definitionId) (.rows (definition u.family) (InstanceScope.ofUse u n) 0 none) body ∧
    rows = Output.enclosed n.line u.family body

theorem expanded_iff : namedSelection codes root fs raw n s = .ok t ↔
    ∃ rows, Expanded codes root fs raw n rows ∧ Output.Flow s rows t := by
  unfold namedSelection Expanded
  cases raw.resolveInputs fs (.pure (.ok codes)) root n.line
  · simp [bind,Except.bind]
  rename_i u
  simp only [bind,Except.bind,Except.ok.injEq,exists_eq_left']
  have eq := Output.enclosed_iff (t := t) (last := Vive.Surface.Frame.FamilyOutput.dedent n.line) (run := perform (provider codes root u.family.file n u.family.definitionId)
    (.rows (definition u.family) (InstanceScope.ofUse u n) 0 none) (s.push (beginFamily n.line u.family))) perform_iff
  simp only [perform,bind_assoc,pure_bind] at eq
  exact eq

end ViveProofs.Parser.Family.Composed
