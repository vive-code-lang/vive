-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Script
import Vive.Compiler.Correspondence.Origins
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.PlaceOperands.Lower
import Vive.Compiler.Correspondence.Frame.Bindings

/-! Select the concrete callees and instruction sequence of a resolved
    script. Physical placement produces a separate worker to compare. -/
namespace Vive.Compiler.Correspondence.Frame
open Core

private def Script.Reader.body (r : Script.Reader) : Package.Body :=
  {decl := r.frame, code := (Array.range r.forms.size).map fun i => (r.fetch i).getD .fault
   unwind := #[], occupied := #[], forgets := []}

def Script.raw (s : Script) : Package.Body := s.reader.body

private def Script.Reader.action (r : Script.Reader) (ctx : Selection.Context) (raw : Package.Body) (i : Nat) :=
  (r.fetch i).bind (ctx.expansion ⟨raw.decl.name,[]⟩ raw i)

/-- Resolve calls and structural key operations in the source frame.
    Semantic successors of an action follow its ordered assignments. -/
def Script.action (s : Script) (ctx : Selection.Context) : Nat → Option Selection.Action :=
  s.reader.action ctx s.raw

private def returns : Instr → Option Bool
  | .ret ok => some ok
  | _ => none

private def exit_ : Statement → Option Bool
  | .halt ok => some ok
  | _ => none

structure Schedule (s : Script) (c : Selection.Context) (graph : Checked) where
  code : Array Instr
  selected : ∀ i ∈ List.range s.forms.size, Selection.Implements code i (s.action c i) (Alignment.refusal graph graph)
  exits : ∀ i ∈ List.range code.size, (code[i]?).bind returns = (s.forms[i]?).bind exit_

def Script.schedule (s : Script) (c : Selection.Context) (graph : Checked) : Result (Schedule s c graph) := do
  let read := s.reader
  let action := read.action c read.body
  let ops ← (Array.range s.forms.size).mapM fun i => do
    if let some a := action i then return a
    -- Check that the placeholder is unreachable once the callees are resolved.
    if read.fetch i matches some (.step (.call ..) ..) then return ⟨[],.fault⟩
    throw s!"unresolved source action {i}"
  let code := Selection.assemble ops
  if same : (∀ i ∈ List.range s.forms.size, Selection.Implements code i (action i) (Alignment.refusal graph graph)) ∧
      ∀ i ∈ List.range code.size, (code[i]?).bind returns = (s.forms[i]?).bind exit_ then
    return ⟨code,same.1,same.2⟩
  else throw "selected calls, prelude or exits differ from authored commands"

theorem Schedule.action (l : Schedule s c graph) (bound : i < s.forms.size)
    (live : Alignment.Live l.code i (Alignment.refusal graph graph)) :
    ∃ ins a, s.fetch i = some ins ∧ c.expansion ⟨s.frame.name,[]⟩ s.raw i ins = some a ∧
      Selection.Sequence l.code i a.last a.pre := by
  have selected := l.selected i (List.mem_range.mpr bound)
  obtain ⟨a,chosen,steps⟩ := selected.visited live
  obtain ⟨ins,site,args⟩ := Option.bind_eq_some.mp chosen
  exact ⟨ins,a,site,args,steps⟩

theorem Schedule.call {i : Nat} (l : Schedule s c graph)
    (site : s.forms[i]? = some (.effect (.call n ts args ws) edge))
    (live : Alignment.Live l.code i (Alignment.refusal graph graph)) :
    ∃ inst symbol yes no, s.next i true edge = some yes ∧ s.next i false edge = some no ∧
      Selection.choose c.source.bindings (.ofCall n ts []) = some inst ∧
      c.linked.selectMethod (.ofCall n ts []) = .ok inst ∧ Selection.instanceOf c.named symbol = some inst ∧
      l.code[i]? = some (.step (.call symbol [] args ws) yes no) := by
  obtain ⟨_,_,fetch,expand,executed⟩ := l.action (Array.getElem?_eq_some_iff.mp site).1 live
  obtain ⟨form,found,fetch⟩ := Option.bind_eq_some.mp fetch
  cases Option.some.inj (site.symm.trans found)
  obtain ⟨yes,left,more⟩ := Option.bind_eq_some.mp fetch
  obtain ⟨no,right,last⟩ := Option.bind_eq_some.mp more
  cases Option.some.inj last
  simp only [Selection.Context.expansion,Selection.action,Selection.plan,Selection.instruction,Script.raw,Script.Reader.body,Script.reader,
    List.zip_nil_right,Option.map_eq_some'] at expand
  obtain ⟨_,⟨sym,picked,rfl⟩,rfl⟩ := expand
  obtain ⟨inst,chosen,matches_,_,same⟩ := Selection.target_selected picked
  exact ⟨inst,sym,yes,no,left,right,chosen,matches_,same,executed⟩

theorem Schedule.halt {i : Nat} (l : Schedule s c graph) (hit : l.code[i]? = some (.ret ok)) :
    s.forms[i]? = some (.halt ok) := by
  have eq := l.exits i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)
  simp only [hit,Option.bind_some,returns] at eq
  obtain ⟨form,read,end_⟩ := Option.bind_eq_some.mp eq.symm
  cases form <;> simp [exit_] at end_
  simpa [end_] using read

/-- The physical placement pass proposes an implementation. The ordered
    source proof checks moves and operand reads against the earlier schedule. -/
def Script.interpret (s : Script) (c : Selection.Context) (graph : Checked)
    (bindings : Bindings c.linked graph := {}) : Result CheckedProc := do
  let (d,code) := Check.PlaceOperands.lower s.products s.scope s.frame s.raw.code
  let (d,code) := Check.LoanLiveness.elaborate s.scope.publics bindings.withoutErr.val d code
  let raw := {s.raw with decl := d,code}
  let inst := ProcInstance.mk d.name []
  let ops ← code.zipIdx.mapM fun (ins,pc) =>
    Selection.materialize code pc (c.expansion inst raw pc ins)
  let rows := Selection.layout ops
  let d := c.frame inst d.name raw none rows
  -- Use the lexical identity from the original instance in diagnostics
  -- from the reconstructed body. Its executable symbol stays specialized.
  let original := (Selection.instanceOf c.named d.name).bind fun i => c.source.definition i.name
  let d := {d with sourceName := (original.map (·.decl.sourceName)).getD d.sourceName}
  unless d.locals.all (fun slot => decide (Selection.Stored c.pool slot)) do throw "missing source byte literal"
  return CheckedProc.ofCode d (rows.map Prod.snd) (calls := bindings.calls.val)

end Vive.Compiler.Correspondence.Frame
