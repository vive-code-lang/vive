-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Elaborated
import Vive.Core.Check.CallTyping.Application
import Vive.Core.Check.OperandTypes

/-! Both descriptor coordinates and all argument indices refer to
    valid slots in the public caller's frame. -/
namespace Vive.Core.Check.CallTyping
open Typing

private theorem keeps (xs : List α) (f : α → StateM Prop β)
    (all : ∀ x ∈ xs, ∀ holds : Prop, holds → ((f x).run holds).2) {holds : Prop} (init_ : holds) :
    ((xs.mapM f).run holds).2 := by
  induction xs generalizing holds with
  | nil => exact init_
  | cons x xs ih =>
    rw [List.mapM_cons]
    change ((xs.mapM f).run ((f x).run holds).2).2
    exact ih (fun a m => all a (.tail _ m)) (all _ (.head _) _ init_)

def Coordinates (g : Env) (w : CallWindow) := OperandScope.Word g w.start ∧ OperandScope.Word g w.count

theorem visits (bound : ∀ i ∈ is_, i < g.slots.size) (words : ∀ w ∈ ws, Coordinates g w) :
    OperandScope.Indices g (.call n ts is_ ws) := by
  let slot : Nat → StateM Prop Nat := fun i ok => (i,ok ∧ i < g.slots.size)
  let win : CallWindow → StateM Prop CallWindow :=
    fun w ok => (w,(ok ∧ OperandScope.Word g w.start) ∧ OperandScope.Word g w.count)
  change ((ws.mapM win).run ((is_.mapM slot).run True).2).2
  exact keeps ws win (fun w h _ ok => ⟨⟨ok,(words w h).1⟩,(words w h).2⟩)
    (keeps is_ slot (fun i h _ ok => ⟨ok,bound i h⟩) True.intro)

theorem Word.read (h : Word (Homes.frame g.slots) a) : OperandScope.Word g a := by
  cases a
  · exact True.intro
  obtain ⟨c,m,ty⟩ := h
  simp only [Homes.frame,List.getElem?_map,Array.getElem?_toList] at m
  obtain ⟨s,hit,rfl⟩ := Option.map_eq_some'.mp m
  refine ⟨(Array.getElem?_eq_some_iff.mp hit).1,?_⟩
  simpa [Env.ty,Env.slot,hit] using ty

theorem bounds (all : ∀ x ∈ xs, Bounds (Homes.frame g.slots) x) :
    (∀ i ∈ indices xs, i < g.slots.size) ∧ (∀ w ∈ projections xs, Coordinates g w) := by
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    simpa [Homes.frame] using (all x hx).1
  intro w hw
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hw
  obtain ⟨left,right⟩ := (all a ha).2 w eq
  exact ⟨left.read,right.read⟩

private theorem array_cell (g : Env) (i) (h : i < g.slots.size) :
    (Homes.frame g.slots)[i]? = some (Homes.cell (g.slot i)) := by
  simp [Homes.frame,Env.slot,h]

private theorem source_cell (d : Proc) (i) (h : i < (Homes.cells d).length) :
    (Homes.cells d)[i]? = some (Homes.cell (slotAt d i)) := by
  have lt : i < d.slots.length := by simpa [Homes.cells] using h
  rw [←indexedSlot]
  simp [Homes.cells,getElem!_def,lt]

theorem Scope.inherited (base : ∀ x ∈ xs, Bounds (Homes.cells d) x) (pref : Homes.cells d <+: Homes.frame g.slots)
    (records : g.record = findDecl? p.records Record.name) (params : g.caller.params = d.params)
    (origin : g.caller.origin = d.origin) : Scope p d xs g := by
  have eq : ∀ i ∈ indices xs, Homes.cell (g.slot i) = Homes.cell (slotAt d i) := by
    intro i mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have lo := (base x hx).1
    have lt : x.1 < g.slots.size := by simpa [Homes.frame] using (Nat.lt_of_lt_of_le lo pref.length_le)
    have first := source_cell d _ lo
    have second := array_cell g _ lt
    obtain ⟨tail,same⟩ := pref
    rw [←same,List.getElem?_append_left lo,first] at second
    exact Option.some.inj second.symm
  exact ⟨records,params,origin,fun i hi => congrArg Homes.Cell.ty (eq i hi),fun i hi => congrArg Homes.Cell.brand (eq i hi)⟩

/-- The emitted target is named by the compiler's dispatch rule. The
    effective call satisfies the argument rule and the emitted operand
    indices all fall within the final frame. -/
structure Origin (p : Program) (scope : ProcedureScope) (ms : MethodLookup) (g : Env) (op : Op) : Prop where
  signature : ∃ issuer token req rs f ts args ws, scope.resolveAt g.caller.layoutSite issuer token = .ok req ∧
    Destination p ms req rs f ts ∧ op = .call f.name ts args ws ∧ Application g f ts args ws ∧
    (∀ i ∈ args, i < g.slots.size)
  indices : OperandScope.Indices g op

theorem Issued.origin (h : Issued p scope ms d d stored op) (kept : stored <+: Homes.frame g.slots)
    (records : g.record = findDecl? p.records Record.name)
    (owner : d.layoutSite = g.caller.layoutSite) (types : d.params = g.caller.params) :
    Origin p scope ms g op := by
  obtain ⟨read,order,limits,origin,params,retained,issue⟩ := h
  obtain ⟨_,f,ts,target,rfl,seq,checks⟩ := resolved issue order
  have pref := retained.trans kept
  have match_ := Scope.inherited limits pref records (params.trans types).symm (origin.trans (congrArg LayoutSite.file owner)).symm
  obtain ⟨args,words⟩ := bounds (g := g) (fun x hx => (limits x hx).extend pref)
  rw [owner] at read
  exact ⟨⟨_,_,_,_,f,ts,_,_,read,target,rfl,checks.application seq match_,args⟩,visits args words⟩

end Vive.Core.Check.CallTyping
