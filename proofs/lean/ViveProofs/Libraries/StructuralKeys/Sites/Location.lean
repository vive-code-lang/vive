-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Sites.Segment
import ViveProofs.Libraries.StructuralKeys.Sites.Transport

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine
open Vive.Compiler.Correspondence
open Vive.Compiler.Optimization (Segment)

variable {t : Surface.Selected linked src catalog root}

/-- Original qualified operation, its reconstructed concrete procedure,
    and the aligned instruction in the actual selected worker. -/
structure Site (t : Surface.Selected linked src catalog root) where
  instance_ : ProcInstance
  raw : Vive.Compiler.Package.Body
  reconstructed : CheckedProc
  selected : CheckedProc
  pc : Nat
  actual : Nat
  inside : pc < raw.code.size
  original : Selection.Original t.selection.context instance_ raw reconstructed
  aligned : Alignment.Site t.selection.meaning t.graph t.selection.forward.names reconstructed selected pc actual

namespace Site
variable (loc : Site t)

def instruction := loc.raw.code[loc.pc]!
def expansion := Selection.plan loc.instance_ loc.raw loc.pc loc.instruction
def typeAt (slot : Nat) := (Check.slotAt loc.raw.decl slot).ty.subst (loc.raw.decl.params.zip loc.instance_.types)
def temporary := loc.raw.decl.slots.length + ((loc.raw.code.extract 0 loc.pc).filter Selection.snapshot).size

/-- A finite ordinary path in both interpreters, ending at aligned
    continuations with exactly the same slot array and memory. -/
def Effect (policy : RunPolicy) (m : Memory) (slots : Slots) (resume : Nat) (updated : Slots) :=
  ∃ dst, Alignment.Site t.selection.meaning t.graph t.selection.forward.names loc.reconstructed loc.selected resume dst ∧
    ∀ stack, Segment t.selection.meaning policy ⟨loc.reconstructed,loc.pc,slots⟩ stack m
        ⟨loc.reconstructed,resume,updated⟩ stack m ∧
      Segment t.graph policy ⟨loc.selected,loc.actual,slots⟩ stack m ⟨loc.selected,dst,updated⟩ stack m

theorem effect (path : Segment t.selection.meaning pol ⟨loc.reconstructed,loc.pc,s⟩ [] m ⟨loc.reconstructed,next,xs⟩ [] m) :
    loc.Effect pol m s next xs := by
  obtain ⟨j,aligned_,ran⟩ := Sites.aligned t.selection.forward loc.aligned path
  exact ⟨j,aligned_,fun stack => ⟨Sites.append_stack path stack,ran stack⟩⟩

private theorem available :
    ∃ a, t.selection.context.expansion loc.instance_ loc.raw loc.pc loc.instruction = some a ∧
      Selection.Sequence loc.reconstructed.code loc.pc a.last a.pre :=
  (loc.original.faithful.2.2.2 loc.pc (List.mem_range.mpr loc.inside)).visited loc.aligned.live

theorem immediate (h : loc.expansion = .immediate ins) : loc.reconstructed.code[loc.pc]? = some ins := by
  obtain ⟨a,expanded,shape⟩ := loc.available
  unfold Selection.Context.expansion Selection.action at expanded
  unfold expansion at h
  rw [h] at expanded
  cases Option.some.inj expanded
  exact shape

theorem issued (cover : Covered t.selection) (request : loc.expansion = .worker kind ty pre args y z)
    (d : Declared src.records (useOf kind) ty k) :
    let name := t.selection.keys.name kind ty
    Selection.Sequence loc.reconstructed.code loc.pc (.step (.call name [] args []) y z) pre ∧
      ∃ q, t.selection.meaning.findProc? name = some q ∧ q.decl.nativeLeaf = none ∧ Meaning kind t.selection.meaning q k := by
  obtain ⟨a,expanded,shape⟩ := loc.available
  unfold Selection.Context.expansion Selection.action at expanded
  unfold expansion at request
  rw [request] at expanded
  obtain ⟨member,_,rfl⟩ := Selection.Recipe.invoked expanded
  obtain ⟨_,call_⟩ := sequence_fetch shape
  obtain ⟨q,_,found,_⟩ := t.selection.forward.lookup _ (loc.aligned.body.calls call_)
  obtain ⟨w⟩ := Sites.logical t cover member q found
  exact ⟨shape,q,found,w.ordinary,w.atPlan d⟩

/-- The public procedure frame comes first, followed by one scratch
    slot for each hash whose destination also supplies its argument. -/
theorem width : loc.selected.decl.slots.length =
    loc.raw.decl.slots.length + (loc.raw.code.filter Selection.snapshot).size := by
  have frame_ := loc.aligned.body.header.1
  have locals := congrArg Array.size frame_.2.2.2.2
  have same : loc.selected.decl.slots.length = loc.reconstructed.decl.slots.length := by
    simp only [Proc.slots,List.length_append]
    simp only [Array.size_map,List.size_toArray] at locals
    rw [frame_.1,locals]
  obtain ⟨_,_,layout,_⟩ := loc.original.assembled
  rw [same,layout]
  simp [Selection.Context.frame,Selection.decl,Proc.slots,Nat.add_assoc]

private theorem after (xs : List α) (keep : α → Bool) (i : Nat) (hit : xs[i]? = some x) (yes : keep x) :
    ((xs.take i).filter keep).length < (xs.filter keep).length := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a xs ih =>
    cases i with
    | zero => cases Option.some.inj hit; simp [yes]
    | succ i =>
      have h := ih i hit
      cases eq : keep a <;> simpa [eq] using h

theorem snapshot_inside (cmd : loc.instruction = .step (.hash i i) y z) :
    loc.temporary < loc.selected.decl.slots.length := by
  have keep : Selection.snapshot loc.instruction = true := by simp [Selection.snapshot,cmd]
  have fetch : loc.raw.code.toList[loc.pc]? = some loc.instruction := by simp [instruction,loc.inside,getElem!_pos loc.raw.code loc.pc loc.inside]
  have more := after loc.raw.code.toList Selection.snapshot loc.pc fetch keep
  rw [loc.width]
  unfold temporary
  apply Nat.add_lt_add_left
  simpa [←Array.length_toList,Array.toList_filter,Array.toList_extract] using more

structure Destination (s : Slots) (i : Nat) : Prop where
  type : loc.typeAt i = .word
  local_ : i < loc.raw.decl.slots.length
  size : s.size = loc.selected.decl.slots.length

variable {loc}

theorem Destination.room (d : loc.Destination s i) : i < s.size := by
  rw [d.size,loc.width]
  exact Nat.lt_of_lt_of_le d.local_ (by omega)

end Site

end ViveProofs.Libraries.StructuralKeys
