-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Sequence
import ViveProofs.Parser.Family.Output.Row
import ViveProofs.Parser.Family.Assembly.Instruction

/-! Each rendered instruction and consumed control retains its authored
    site. A control contributes its decisions and no instruction text. -/
namespace ViveProofs.Parser.Family.Staged
open Vive.Surface.Frame (ExpandedRow FamilyBody)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.FamilyAssembly (Pick render schedule leafEnd?)

theorem leaf_span (live : i < lines.size) (picked : leafEnd? lines i head = some stop) : i < stop ∧ stop ≤ lines.size := by
  simp [leafEnd?,guard] at picked
  split at picked <;> try contradiction
  split at picked <;> try contradiction
  cases picked
  exact ⟨(FamilyBody.seek_bounds ..).1,(FamilyBody.seek_bounds lines _ _ (i+1) _).2 live⟩

/-- The selected row is inside an authored block or supplies an
    unescaped machine row to its caller. Fragment calls take arguments. -/
theorem instruction_iff (d : Vive.Surface.Frame.DeclarationFamily) (j : Nat) :
    Vive.Surface.Frame.FamilyAssembly.instruction d j ↔
      let line := d.body[j]!
      let row := line.toSubstring.trimLeft
      j ∉ (Vive.Source.AssemblyText.templateRows d.body d.assembly).operands ∧
        ¬Vive.Surface.Frame.FamilyDirective.invokes line.toSubstring ∧ row.front ≠ '|' ∧
        (j ∈ (Vive.Source.AssemblyText.templateRows d.body d.assembly).instructions ∨
         Vive.Surface.Frame.FamilyBody.content line ∧
         (row.takeWhile fun c => !c.isWhitespace).toString ∉
           ["asm", "target", "clobber", "operand", "instructions", "..body"]) := by
  simp only [Vive.Surface.Frame.FamilyAssembly.instruction,Vive.Surface.Frame.DeclarationFamily.head,
    Vive.Surface.Frame.AssemblyHead.read,d.literal.property,
    Vive.Source.AssemblyText.TemplateRows.contains]
  by_cases pipe : d.body[j]!.toSubstring.trimLeft.front = '|'
  · simp [pipe]
  by_cases operand : (Vive.Source.AssemblyText.templateRows d.body d.assembly).operands.contains j
  · simp [operand,Std.HashMap.mem_iff_contains]
  split <;> simp_all [Std.HashMap.mem_iff_contains,Std.HashSet.mem_iff_contains,and_assoc]

def Emits {u : Use} (p : Pick u) (pad : String) (result : Except String ExpandedRow) :=
  let d := u.family
  let j := p.slot.val
  if p.consumed then Except.ok (d.selectionRow j p.env.keys) = result
  else if Vive.Surface.Frame.FamilyAssembly.instruction d j then
    Assembly.LiteralOutcome d.file (Collection.site d j p.env.keys) d.body[j]! p.indent p.env.values pad result
  else
    Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody d.body j) d.file (Collection.callSite d j p.env.keys p.env.values (instance? := u.author?.bind (·.instance?))) d.body[j]! p.indent
      (Vive.Surface.Frame.Assembly.bindings d.literal j p.env.values) pad (d.locals.workers[j]?.bind (·.schema?)) result

theorem line_iff {p : Pick u} : p.line pad = result ↔ Emits p pad result := by
  cases h : p.consumed <;> simp only [Pick.line,Emits,h,Bool.false_eq_true,↓reduceIte]
  split
  · exact Assembly.literal_row _
  · exact Assembly.issued_iff

theorem Emits.origin {p : Pick u} (h : Emits p pad (.ok r)) :
    r.origin.file = some u.family.file ∧ r.origin.number = u.family.firstLine+p.slot.val := by
  simp only [Emits] at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  split at h
  · exact h.origin
  · exact Assembly.Issued.origin h

/-- An instruction keeps its literal scope. Other rows bind worker
    roles under the actual argument environment. -/
def emittedScope (p : Pick u) :=
  (p.env.keys, if p.consumed then none else
    if Vive.Surface.Frame.FamilyAssembly.instruction u.family p.slot.val then none else some p.env.values)

def emittedSite (p : Pick u) :=
  Collection.site u.family p.slot.val (emittedScope p).1 (emittedScope p).2

theorem Emits.mapping {p : Pick u} (h : Emits p pad (.ok r)) :
    ∃ ps, Assembly.Mapping u.family.body[p.slot.val]! (emittedSite p) r ps := by
  cases recorded : p.consumed with
  | true =>
    simp only [Emits,recorded,↓reduceIte,Except.ok.injEq] at h
    subst r
    simp only [emittedSite,emittedScope,recorded,↓reduceIte]
    let row := u.family.body[p.slot.val]!
    let ps : List Diagnostics.Substitution.Segment := [⟨row.toList,some ""⟩]
    refine ⟨ps,rfl,by simp [ps,row],rfl,?_⟩
    exact Diagnostics.Substitution.fold_column ps (Collection.site u.family p.slot.val p.env.keys)
  | false =>
    by_cases literal : Vive.Surface.Frame.FamilyAssembly.instruction u.family p.slot.val <;>
      simp only [Emits,emittedSite,emittedScope,recorded,Bool.false_eq_true,literal,↓reduceIte] at h ⊢
    · obtain ⟨_,_,mapped⟩ := h.mapping
      exact ⟨_,mapped⟩
    · obtain ⟨_,_,mapped⟩ := h.mapping
      exact ⟨_,mapped.fragment,mapped.source,mapped.output,mapped.column⟩

inductive Written (u : Use) (pad : String) : List (Pick u) → List ExpandedRow → Prop where
  | nil : Written u pad [] []
  | cons (row : Emits pick pad (.ok value)) (more : Written u pad ps vs) :
      Written u pad (pick::ps) (value::vs)

theorem rows_iff (ps : List (Pick u)) :
    ps.mapM (Pick.line pad) = .ok rows ↔ Written u pad ps rows := by
  induction ps generalizing rows with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons p ps ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨v,first,rest⟩ := Vive.Core.Result.bind_ok h
      obtain ⟨vs,more,eq⟩ := Vive.Core.Result.bind_ok rest
      cases eq
      exact .cons (line_iff.mp first) (ih.mp more)
    · intro h
      cases h with
      | cons row more =>
        rw [line_iff.mpr row]
        simp only [bind,Except.bind,ih.mpr more,pure,Except.pure]

theorem Written.member {i : Nat} (h : Written u pad picks rows) (at_ : rows[i]? = some row) :
    ∃ p : Pick u, picks[i]? = some p ∧ Emits p pad (.ok row) := by
  induction h generalizing i with
  | nil => simp at at_
  | cons first _ ih =>
    cases i with
    | zero => cases at_; exact ⟨_,rfl,first⟩
    | succ n => exact ih at_

def Output (u : Use) (pad : String) (rows : List ExpandedRow) :=
  ∃ picks, selection u = .ok picks ∧ Written u pad picks rows

theorem render_iff : render u pad = .ok rows ↔ Output u pad rows := by
  rw [projection]
  constructor
  · intro h
    obtain ⟨ps,found,written⟩ := Vive.Core.Result.bind_ok h
    exact ⟨ps,found,(rows_iff _).mp written⟩
  · rintro ⟨ps,found,written⟩
    rw [found]
    exact (rows_iff _).mpr written

inductive Interrupted (u : Use) (pad msg : String) : List (Pick u) → Prop
  | here (row : Emits p pad (.error msg)) : Interrupted u pad msg (p::ps)
  | later (row : Emits p pad (.ok value)) (more : Interrupted u pad msg ps) : Interrupted u pad msg (p::ps)

theorem interrupted_iff (ps : List (Pick u)) :
    ps.mapM (Pick.line pad) = .error msg ↔ Interrupted u pad msg ps := by
  induction ps with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons p ps ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      cases head : p.line pad with
      | error e => rw [head] at h; cases h; exact .here (line_iff.mp head)
      | ok value =>
        apply Interrupted.later (line_iff.mp head)
        apply ih.mp
        cases rest : ps.mapM (Pick.line pad) <;> simp_all only [bind,Except.bind,pure,Except.pure,reduceCtorEq,Except.error.injEq]
    · intro h
      cases h with
      | here row => rw [line_iff.mpr row]; rfl
      | later row more =>
        rw [line_iff.mpr row]
        simp only [bind,Except.bind,ih.mpr more]

def Rejection (u : Use) (pad msg : String) :=
  selection u = .error msg ∨ ∃ ps, selection u = .ok ps ∧ Interrupted u pad msg ps

theorem rejected_iff : render u pad = .error msg ↔ Rejection u pad msg := by
  rw [projection]
  unfold Rejection
  cases selection u <;> simp [Except.bind,interrupted_iff]

end ViveProofs.Parser.Family.Staged
