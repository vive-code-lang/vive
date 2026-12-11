-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Compiler.Optimization.Tags
import Vive.Core.Optimize.Elision.Provider

/-! The shape of a fresh activation is known for locals without byte
initializers. If the entry has no incoming call, its initial formal
arguments always come from the public caller. -/
namespace Vive.Compiler.Optimization.Tags
open Core Reference FrameOccupancy.Composition
variable {p : Checked} {q root caller : CheckedProc} {i pc : Nat} {args : Slots}

private def calls (name : String) : Instr → Bool
  | .step (.call target ..) .. => name == target
  | _ => false

private def called (p : Checked) (q : CheckedProc) := p.procs.any fun r => r.code.any (calls q.decl.name)

private theorem called_at (present : caller ∈ p.procs)
    (site : caller.code[pc]? = some (.step (.call name ts xs ws) y n))
    (found : p.procs.find? (·.decl.name == name) = some q) : called p q := by
  have match_ : (q.decl.name == name) = true := List.find?_some (p := fun x : CheckedProc => x.decl.name == name) found
  exact List.any_eq_true.mpr ⟨caller,present,Array.any_eq_true'.mpr ⟨_,Array.mem_of_getElem? site,match_⟩⟩

private def formal (records : List Record) (a : Slot) : Option Bool :=
  if !a.live then some false else if layout records a.ty = .word then some true else none

private theorem formal_tag (typed : Inputs records d args) (slot : d.args[i]? = some a)
    (found : formal records a = some b) : known b args[i]?.join := by
  unfold formal at found
  split at found
  · rename_i no
    cases found
    have present := typed.present i a slot
    right
    have h : a.live = false := by simpa using no
    refine ⟨rfl,?_⟩
    rw [h] at present
    simpa using present
  split at found <;> try contradiction
  rename_i yes shape
  obtain ⟨v,val,tag⟩ := typed.stored i a slot (by simpa using yes)
  rw [shape] at tag
  cases tag
  rw [CallInventory.value_eq_join] at val
  left; exact ⟨_,val⟩

def seed (p : Checked) (q : CheckedProc) : Table :=
  let args := if called p q then [] else
    Analysis.Indexed.filterMap q.decl.args fun i a => (formal p.records a).map (i,·)
  let n := q.decl.args.length
  args ++ Analysis.Indexed.filterMap q.decl.locals fun i a =>
    if a.byteSource.isNone then some (n+i,false) else none

private theorem seed_held (width : args.size = q.decl.args.length)
    (inputs : called p q = false → Inputs p.records q.decl args) : Held (seed p q) (entrySlots q args) := by
  intro tag member
  rcases List.mem_append.mp member with arg | local_
  · split at arg <;> try contradiction
    rename_i public_
    obtain ⟨⟨slot,i⟩,position,hit⟩ := List.mem_filterMap.mp arg
    obtain ⟨b,tag,rfl⟩ := Option.map_eq_some.mp hit
    have found := List.mem_zipIdx_iff_getElem?.mp position
    have inside := (List.getElem?_eq_some_iff.mp found).1
    simpa [means,entrySlots_arg (show i < args.size by omega)]
      using formal_tag (inputs (by simpa using public_)) found tag
  · obtain ⟨⟨slot,i⟩,position,hit⟩ := List.mem_filterMap.mp local_
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i vacant
    cases hit
    right
    refine ⟨rfl,entry_vacant (by omega) ?_⟩
    simpa [width,Nat.add_sub_cancel_left,List.mem_zipIdx_iff_getElem?.mp position] using vacant

theorem publicFrame (typed : Inputs p.records q.decl args) : Held (seed p q) (entrySlots q args) :=
  seed_held typed.arity (fun _ => typed)

theorem callFrame (member : caller ∈ p.procs) (arity : args.size = q.decl.args.length)
    (site : caller.code[pc]? = some (.step (.call name ts xs ws) y n))
    (found : p.findProc? name = some q) : Held (seed p q) (entrySlots q args) :=
  seed_held arity fun h => by
    have reached := called_at member site (by simpa only [Checked.findProc?_eq] using found)
    rw [h] at reached
    contradiction

private theorem seed_entered (arrived : Provider.Arrival p policy grant root (entrySlots root args) q start)
    (inside : root ∈ p.procs) (width : start.size = q.decl.slots.length) (typed : Inputs p.records root.decl args) :
    Held (seed p q) start := by
  cases arrived with
  | root => exact seed_held typed.arity (fun _ => typed)
  | called outer _ _ site _ found =>
    apply seed_held (by simpa [entrySlots,Proc.slots] using width)
    intro h
    have has := called_at (outer.member inside) site found
    rw [h] at has
    contradiction

def table (p : Checked) (q : CheckedProc) (plan : Thunk CallFrame.Plan) :=
  Thunk.mk fun _ => tracker.inferWith plan q (seed p q) join

theorem at_visit (entered : Provider.Arrival p policy grant root (entrySlots root args) q start)
    (visited : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (member : root ∈ p.procs) (arity : start.size = q.decl.slots.length) (typed : Inputs p.records root.decl args) :
    Held (Flow.row (table p q plan).get pc) slots :=
  tracker.onVisitWith visited arity (seed_entered entered member arity typed) joined

end Vive.Compiler.Optimization.Tags
