-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Settlement
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Samples
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Parent

/-! An indexed sequence passed to a worker comes from the exact
    resident path of the authored operand. Recover the parent and
    one ordered visit for each subscript from the active prefix. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order.Serial (Entry Visit)
open Indexed (PathRead)
open Indexed.Residents (Resolved Selection Parent material)
variable {p : Frame.Order.Program} {worker : Entry σ} {policy : RunPolicy} {oracle : Provider.Oracle σ} {now : Visit σ}

private theorem loan (h : Indexed.Residents.Route p worker.proc stop leaf copy_ ty src first_ rest)
    (width : Indexed.Residents.Width worker) (at_ : now.here p policy oracle worker stop) :
    ∃ v, liveAt now.slots copy_.src = .ok (.reference v) := by
  induction h with
  | last _ cell _ =>
    obtain ⟨_,item,_,_,_,got⟩ := Indexed.Residents.Held.previous cell.toHeld width at_
    exact ⟨item,got⟩
  | more _ _ _ ih => exact ih

theorem Traversal.read (h : Traversal x p worker.proc pc slot_ path) (width : Indexed.Residents.Width worker)
    (call : now.here p policy oracle worker pc) (read_ : readPlace now.slots slot_ path = .ok raw) :
    ∃ item selected, (raw = item ∨ raw = .reference item) ∧ Parent x p policy oracle worker selected.first.visit (material selected.raw) ∧
      Resolved p policy oracle worker selected h.ty h.src h.first h.rest h.leaf item now := by
  have held := h.at_
  obtain ⟨item,same,seen⟩ : ∃ item, (raw = item ∨ raw = .reference item) ∧ readPlace now.slots h.copy.src h.copy.path = .ok item := by
    rcases held.2 with eq | ⟨plain,deref⟩
    · exact ⟨raw,.inl rfl,by rwa [held.1,eq]⟩
    · obtain ⟨item,got⟩ := loan h.route width call
      refine ⟨item,.inr ?_,?_⟩
      · rw [plain,Custody.read_select,←held.1,got] at read_
        exact Except.ok.inj read_.symm
      · rw [deref,Custody.read_select,got]
        rfl
  obtain ⟨sel,picked⟩ := h.route.read width call seen
  exact ⟨item,sel,same,h.origin.parent width picked.here picked.parent,picked⟩

structure IndexedValue (scope : PlaceScope) (e : Surface.Expr) (input : NamedInput)
    (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (at_ : Visit σ) (pc slot_ : Nat) (path : Core.PlacePath) (raw : Reference.Value) where
  source : PlaceRead scope e input
  route : Traversal source.toPathRead p worker.proc pc slot_ path
  selected : Indexed.Residents.Selection σ
  item : Reference.Value
  projection : raw = item ∨ raw = .reference item
  root : Parent source.toPathRead p policy oracle worker selected.first.visit (material selected.raw)
  value : Resolved p policy oracle worker selected route.ty route.src route.first route.rest route.leaf item at_

variable {z : IndexedValue scope e input p policy oracle worker now pc slot_ path raw}

theorem IndexedValue.authored (z : IndexedValue scope e input p policy oracle worker now pc slot_ path raw) :
    z.source.path.rebuild = Grants.parent e ∧ z.source.names = scope.names ∧
    z.selected.samples.map (·.input.expr) = z.source.path.coordinates ∧
    z.selected.samples.map (·.input.fields) = z.source.path.selectors ∧
    ∀ v ∈ z.selected.samples, v.input.coordinate.Known p.script v.input.value := by
  obtain ⟨items,fields⟩ := Indexed.Index.written z.source.written z.route.syntax_
  have order : z.selected.samples.map Indexed.Sample.input = z.route.first::z.route.rest := by
    simp [Indexed.Residents.Selection.samples,z.value.head,z.value.tail_]
  rw [←order,List.map_map] at items fields
  refine ⟨z.source.authored,z.source.lexical,items,fields,?_⟩
  intro v hit
  apply z.route.coords
  rw [←order]
  exact List.mem_map_of_mem hit

theorem IndexedValue.unique {item : Reference.Value} (z : IndexedValue scope e input p policy oracle worker now pc slot_ path raw) :
    Indexed.Residents.Selects p.graph.records worker.proc.decl.layoutSite z.route.ty (material z.selected.raw) z.selected.keys z.route.leaf item ↔
      item = z.item :=
  ⟨fun other => (other.unique z.value.value).2,fun e => e.symm ▸ z.value.value⟩

def Sourced (x : Bound plan inv p worker.proc e input) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (now : Visit σ) (raw : Reference.Value) :=
  (∃ root keys owner, lexicalPath? p.script plan.arguments.scope e = some (root,keys) ∧ Capture.operand p.script root = .ok (.reg owner) ∧
    FieldLoan.Follows p now.slots owner keys raw) ∨
  (∃ r : Received e input p worker.proc inv.pc x.slot x.path, r.Delivered policy oracle now raw) ∨
  (∃ r : Opened e input p worker.proc inv.pc x.slot x.path, r.Delivered policy oracle now raw) ∨
  Nonempty (IndexedValue plan.arguments.scope e input p policy oracle worker now inv.pc x.slot x.path raw)

theorem Bound.originates (x : Bound plan inv p worker.proc e input) (width : Indexed.Residents.Width worker)
    (here : now.here p policy oracle worker inv.pc) (read_ : readPlace now.slots x.slot x.path = .ok raw) :
    Sourced x policy oracle now raw := by
  cases spell : lexicalPath? p.script plan.arguments.scope e with
  | some path =>
    obtain ⟨root,keys⟩ := path
    obtain ⟨owner,hit,_,val⟩ := x.field spell
    exact .inl ⟨root,keys,owner,spell,hit,(val _ _).mpr read_⟩
  | none =>
    have unnamed : (plan.arguments.scope.path? (parent e)).isNone := by simpa [lexicalPath?] using spell
    rcases x.indexed unnamed with ⟨⟨r⟩⟩ | ⟨⟨r⟩⟩ | ⟨source,⟨path⟩⟩
    · exact .inr (.inl ⟨r,r.delivered here read_⟩)
    · exact .inr (.inr (.inl ⟨r,r.delivered here read_⟩))
    · obtain ⟨item,selected,same,owner,found⟩ := path.read width here read_
      exact .inr (.inr (.inr ⟨source,path,selected,item,same,owner,found⟩))

end Vive.Compiler.Correspondence.Framed.Grants
