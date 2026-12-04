-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Compilation
import Vive.Core.KeyLower.Entry

/-! Host data are described by the original compiled declaration.
    Specialization can reorder records and move the literal pool.
    It preserves the declared argument order and field layouts. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference
open KeyLower (ports port)

private theorem Binding.transfer (h : Binding rs ty x start v added) (same : Check.SameLookup rs ts) :
    Binding ts ty x start v added := by
  induction h using Binding.rec (motive_2 := fun pairs first values extra _ => Items ts pairs first values extra)
  case record n record_ inputs first values extra lookup len _ ih =>
    have named := congrFun same n
    simp only [findDecl?_eq] at named
    exact .record (named.symm.trans lookup) len ih
  all_goals constructor <;> assumption

private theorem Arguments.transfer (h : Arguments rs ss xs start args extra) (same : Check.SameLookup rs ts)
    (layout : ss.map (port a) = ds.map (port b)) : Arguments ts ds xs start args extra := by
  induction h generalizing ds with
  | nil =>
    cases ds
    · exact .nil
    contradiction
  | vacant empty _ ih =>
    cases ds <;> try contradiction
    obtain ⟨head,tail⟩ := List.cons.inj layout
    have eq := congrArg KeyLower.Port.live head
    exact .vacant (eq.symm.trans empty) (ih tail)
  | live ready bound _ ih =>
    cases ds <;> try contradiction
    obtain ⟨head,tail⟩ := List.cons.inj layout
    have eq := congrArg KeyLower.Port.live head
    have type_ := congrArg KeyLower.Port.ty head
    refine .live (eq.symm.trans ready) ?_ (ih tail)
    simp only [port] at type_
    rw [←type_]
    exact bound.transfer same

structure Parameters (rs : List Record) (source : Proc) (ts : List Record) (d : Proc) : Prop where
  records : Check.SameLookup rs ts
  formals : ports source = ports d

theorem Parameters.trans (l : Parameters rs source ts d) (r : Parameters ts d us target) :
    Parameters rs source us target :=
  ⟨l.records.trans r.records,l.formals.trans r.formals⟩

theorem Parameters.reverse (h : Parameters rs source ts d) : Parameters ts d rs source :=
  ⟨h.records.symm,h.formals.symm⟩

theorem Parameters.arguments (h : Parameters rs source ts d) : Arguments rs source.args xs start slots data ↔
    Arguments ts d.args xs start slots data :=
  ⟨fun yes => yes.transfer h.records h.formals,fun yes => yes.transfer h.records.symm h.formals.symm⟩

theorem Parameters.valid (h : Parameters rs source ts d) : ValidInputs rs source.args xs ↔ ValidInputs ts d.args xs := by
  constructor
  · intro inputs
    obtain ⟨_,_,bound⟩ := inputs.bind 0
    exact (h.arguments.mp bound).valid
  intro inputs
  obtain ⟨_,_,bound⟩ := inputs.bind 0
  exact (h.arguments.mpr bound).valid

private theorem declined (q : CheckedProc) : ports q.declineAssembly.decl = ports q.decl := by
  unfold CheckedProc.declineAssembly
  split <;> rfl

theorem Prepared.parameters (h : Prepared p name g proc) (compiled : check src = .ok p)
    (root : p.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) : Parameters p.records q.decl g.records proc.decl := by
  obtain ⟨base,lower,rfl⟩ := h.specialized
  have seen := h.resolved
  rw [Checked.declined_find] at seen
  obtain ⟨target,found,rfl⟩ := Option.map_eq_some.mp seen
  have reorders := (lowerKeys_records lower).symm
  exact ⟨findDecl?_perm reorders (check_records_distinct compiled),
    ((declined target).trans (KeyLower.checked_ports compiled root local_ lower found)).symm⟩

theorem file_parameters (src : Vive.Compiler.fromFiles files cfg = .ok p)
    (root : p.findProc? name = some q) (local_ : q.decl.nativeLeaf = none)
    (prepared : prepareHostEntry p name = .ok entry) : Parameters p.records q.decl entry.program.records entry.proc.decl := by
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,checked⟩ := Result.bind_ok src
  exact (Prepared.checked prepared).parameters checked root local_

theorem Parameters.bound {e : Vive.Core.HostEntry} (h : Parameters rs d e.program.records e.proc.decl)
    (made : prepareHostEntry p name = .ok e) :
    e.bind xs = .ok (args,m) ↔ ∃ added, Arguments rs d.args xs e.program.byteData.size args.toList added ∧
      m = {regions := e.program.byteData.map ByteArray.mk ++ added} := by
  rw [HostEntry.bound made,Initial]
  simp only [h.arguments]

/-- The public binder accepts exactly the inputs of the original
    declaration. Its descriptors start after the selected literal
    pool, and every nested field is read in the declared order. -/
theorem file_arguments (src : Vive.Compiler.fromFiles files cfg = .ok p)
    (root : p.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) (made : prepareHostEntry p name = .ok e) :
    e.bind xs = .ok (args,m) ↔ ∃ added, Arguments p.records q.decl.args xs e.program.byteData.size args.toList added ∧
      m = {regions := e.program.byteData.map ByteArray.mk ++ added} := by
  exact (file_parameters src root local_ made).bound made

/-- Any data matching the source signature give the actual public
    response or exhaustion under the selected ordinary policy. -/
theorem run_declared (lib : Execution.Specialization.Library) (src : Vive.Compiler.fromFiles files = .ok p)
    (root : p.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) (made : prepareHostEntry p name = .ok e)
    (fragment : ViveProofs.Typing.Producer.Fragment e.program) (tags : Typed.WordTags p.records)
    (ordinary : Typed.Unscheduled e.program) (values : ValidInputs p.records q.decl.args xs) :
    Response e.program e.proc xs policy fuel (runHostObserved p name xs fuel policy) := by
  obtain ⟨_,lower,same⟩ := (Prepared.checked made).specialized
  have sized : Typed.WordTags e.program.records := by
    rw [←same]
    exact fun r h => tags _ ((lowerKeys_records lower).subset h)
  exact run_compiled lib src made fragment sized ordinary ((file_parameters src root local_ made).valid.mp values)

end ViveProofs.HostEntry
