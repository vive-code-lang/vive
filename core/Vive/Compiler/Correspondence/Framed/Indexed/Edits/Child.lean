-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Origin
import Vive.Compiler.Correspondence.Framed.Indexed.Prepare
import Vive.Compiler.Correspondence.ResidentEdit.Worker

/-! An exclusive child has no receiver slot of its own. The bounded
    adapter selects a row relative to the child. Its handler must
    implement the remaining path of this very assignment. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Child
open Core
open Frame.Order (Reached)

def editor (w : Store) : EditorSource :=
  ⟨w.toResidentSource,⟨0,w.indexed⟩⟩

def arguments (window : ChildWindow) (coords : List Nat) (item : Nat) :=
  [0,window.first,window.count] ++ coords ++ [item]

def Supplied (facts : Frame.Homes.Facts) (slots : List Nat) (a : Assignment) :=
  slots.map (fun k => Frame.Homes.original facts (.reg k)) =
    a.indices.map (fun i => Frame.Homes.original facts i.value.saved)

instance : Decidable (Supplied facts slots a) := by unfold Supplied; infer_instance

theorem Supplied.values (ok : Supplied facts slots a) (known : Frame.Homes.Holds facts s) :
    slots.map (fun k => Reference.readArg s (.reg k)) =
      a.indices.map (fun i => Reference.readArg s i.value.saved) := by
  have same (k) := (Frame.Homes.original_reads known k).1
  have values := congrArg (List.map (Reference.readArg s)) ok
  simpa only [List.map_map,Function.comp_def,same] using values

structure Dispatch (w : Store) (p : Frame.Order.Program) (q : CheckedProc)
    (a : Assignment) (window : ChildWindow) (accept refuse pc : Nat) where
  name : String
  coords : List Nat
  yes : Nat
  no : Nat
  call : q.code[pc]? = some (.step (.call name [] (arguments window coords a.item) []) yes no)
  supplied : Supplied (Frame.Homes.known q pc) coords a
  committed : Reached p q accept yes
  refused : Reached p q refuse no
  adapter : CheckedProc
  found : p.graph.findProc? name = some adapter
  selected : ResidentEdit.Selected p.graph adapter
  bounded : selected.kind = .child
  edited : Workers.Valid (editor w) p.graph selected.proof.call.handler

private def dispatch (w : Store) (sites : Sites p q) (a : Assignment)
    (window : ChildWindow) (accept refuse pc : Nat) :
    Result (PLift (Nonempty (Dispatch w p q a window accept refuse pc))) :=
  match at_ : q.code[pc]? with
  | some (.step (.call name [] args []) yes no) => do
    let coords := (args.drop 3).take a.indices.length
    if h : args = arguments window coords a.item ∧ Supplied (sites.homes pc) coords a ∧
        (accept,yes) ∈ sites.pcs.val ∧ (refuse,no) ∈ sites.pcs.val then
      match found : p.graph.findProc? name with
      | some adapter =>
        let some sel := ResidentEdit.selected? p.graph adapter | throw "missing resident adapter"
        if bounded : sel.kind = .child then
          let edited ← Workers.editor (editor w) p.graph sel.proof.call.handler
          return ⟨⟨name,coords,yes,no,by rwa [h.1] at at_,sites.known pc ▸ h.2.1,
            (sites.pcs.property ..).mp h.2.2.1,(sites.pcs.property ..).mp h.2.2.2,adapter,found,sel,bounded,edited.down⟩⟩
        else throw "expected a bounded child adapter"
      | none => throw "missing child adapter"
    else throw s!"different child assignment at {pc}"
  | _ => .error "missing child assignment"

def item (a : Assignment) (site : Nat) : Frame.Lifetime :=
  ⟨.reg a.item,.reg a.item,a.rhs.ready,site⟩

/-- The adapter consumes the index values at their lexical evaluation
    points and the replacement at the end of the right-hand side. -/
theorem Dispatch.observed (d : Dispatch w p q a window accept refuse pc)
    (known : Frame.Homes.Holds (Frame.Homes.known q pc) slots)
    (width : initial.size = q.decl.slots.length) (pts : Capture.Record p q policy initial slots events site seen)
    (indices : ∀ i ∈ a.indices, i.value.Valid p q site) (value : (item a site).Available p q) :
    d.coords.map (fun k => Reference.readArg slots (.reg k)) =
      a.indices.map (fun i => Reference.readArg (seen i.value.ready).slots i.value.value) ∧
    Reference.liveAt slots a.item = Reference.liveAt (seen a.rhs.ready).slots a.item := by
  constructor
  · rw [d.supplied.values known]
    exact List.map_congr_left (fun i mem => ((indices i mem).read width pts).2.2.2.2)
  · obtain ⟨_,_,eq⟩ := pts.at_ _ value.point ⟨value.le,Nat.le_refl site⟩
    let r := item a site
    change r.point.value r.stop slots = r.point.value r.start (seen r.start).slots at eq
    rw [value.atLast,r.atFirst] at eq
    exact eq

def Valid (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) :=
  ∃ window site refuse, p.script.childBounds? q.decl w.receiver = some window ∧
    Capture.lookup p.script w.committed = .ok (site+1) ∧ Capture.lookup p.script w.refused = .ok refuse ∧
    (item a site).Available p q ∧ (∀ i ∈ a.indices, i.value.Valid p q site) ∧
    ∀ pc, Reached p q site pc → Approach p q site (fun j => Nonempty (Dispatch w p q a window (site+1) refuse j)) pc

def check (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment)
    (table : Thunk (Result (Sites p q))) : Result (PLift (w.kind = "mutslice" → Valid w p q a)) := do
  if other : w.kind ≠ "mutslice" then return ⟨fun eq => (other eq).elim⟩
  match child : p.script.childBounds? q.decl w.receiver,
      yes : Capture.lookup p.script w.committed, no : Capture.lookup p.script w.refused with
  | some window,.ok (site+1),.ok refuse =>
    if held : (item a site).Available p q ∧ ∀ i ∈ a.indices, i.value.Valid p q site then
      let sites ← table.get
      let all ← sites.each site _ (approach p q sites site _ (dispatch w sites a window (site+1) refuse) q.code.size)
      return ⟨fun _ => ⟨window,site,refuse,child,yes,no,held.1,held.2,all.down⟩⟩
    else throw "child assignment operands changed before dispatch"
  | _,_,_ => throw "missing child window or assignment outcome"

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Child
