-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.C.Views.Worker.Parser
import Vive.Core.Native.ViewC.Public
import Vive.Core.Native.ViewC.Rules

namespace Vive.Core.Native.ViewC

def object : Ty → Option C.Views.Kind
  | .boolean => some .flag
  | .fp _ => some .word
  | .octet => some (.fixed IntDomain.octet.rep)
  | .integer t =>
    let r := t.storage.rep
    some (if r == IntDomain.word.rep || r == ⟨false,.u32⟩ then .word else .fixed r)
  | .ref .word => some .loan
  | ty => kind? ty

def types (args : List Slot) (decls : C.Views.Vars) :=
  args.map (object ∘ (·.ty)) = decls.map (fun v => some v.mode.kind)

instance : Decidable (types slots vars) := by unfold types; infer_instance

def frameLayout (q : CheckedProc) (w : C.Views.Worker) :=
  types q.decl.args w.params ∧ types q.decl.locals w.locals ∧
    Reference.VacantLocals q w.locals.length ∧ q.decl.nativeLeaf.isNone

instance : Decidable (frameLayout q w) := by unfold frameLayout; infer_instance

def layout (q : CheckedProc) (w : C.Views.Worker) := w.entry = C.label 0 ∧ frameLayout q w
instance : Decidable (layout q w) := by unfold layout; infer_instance

def atPC (q : CheckedProc) (w : C.Views.Worker) (pc : Nat) :=
  match q.code[pc]?,w.fetch (C.label pc) with
  | some i,some b => block w.vars i b
  | _,_ => False

instance : Decidable (atPC q w pc) := by unfold atPC; split <;> infer_instance

structure Fits (q : CheckedProc) (w : C.Views.Worker) : Prop where
  entry : layout q w
  code : ∀ pc ∈ List.range q.code.size, atPC q w pc

theorem Fits.site (fits : Fits q w) (at_ : q.code[pc]? = some ins) :
    ∃ b, w.fetch (C.label pc) = some b ∧ block w.vars ins b := by
  have rule := fits.code pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp at_).1)
  cases fetch : w.fetch (C.label pc) <;> simp only [atPC,at_,fetch] at rule
  exact ⟨_,rfl,rule⟩

structure Image (graph : Checked) (name symbol : String) (unit : C.TranslationUnit) where
  proc : CheckedProc
  found : graph.findProc? name = some proc
  definition : C.Views.Definition unit.definitions symbol
  located : C.Views.locate symbol unit.definitions = some definition
  fits : Fits proc definition.worker

def inspectUnit (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Image p name symbol unit) := do
  match found : p.findProc? name with
  | none => throw s!"missing selected worker {name}"
  | some q =>
    match located : C.Views.locate symbol unit.definitions with
    | none => throw s!"unrecognized byte worker {symbol}"
    | some d =>
      if shape : layout q d.worker then
        if body : ∀ pc ∈ List.range q.code.size, atPC q d.worker pc then
          return ⟨q,found,d,located,shape,body⟩
        else throw s!"{name}: C statements differ"
      else throw s!"{name}: C parameter or local types differ"

end Vive.Core.Native.ViewC
