-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Admission
import Vive.Core.Check.Capabilities.Neutral
import Vive.Core.Check.Capabilities.Faults
import Vive.Core.Check.ProcedureNames
import Vive.Core.KeyLower.Workers

/-! Protocol grants depend on the worker's instructions, cuts and
    its callees' capability frames. Pruning and restoring the public
    names of value inputs preserve these data. -/
namespace Vive.Core.Capabilities
open Typing (Protocols Authorized Fork exits)
open KeyLower (Rescoped)

private theorem profile (h : Rescoped a b) :
    b.decl.name = a.decl.name ∧ b.decl.capabilities = a.decl.capabilities ∧
    visible b = visible a ∧ usesSchedule b = usesSchedule a := by
  induction h <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | assumption

private theorem events (h : Rescoped a b) (ok : Typing.Faults.Covers f a) : Typing.Faults.Covers f b := by
  induction h with
  | same => exact ok
  | hide _ ih => exact ⟨ih.linked,ih.callback,ih.events⟩

private theorem remap (h : Rescoped a b) (ok : Protocols p a held faults) : Protocols p b held faults := by
  induction h <;> assumption

/-- The source lookup of every selected worker recovers its former
    declaration before the exposure of private or value inputs. -/
def Projection (p graph : Checked) :=
  ∀ q ∈ graph.procs, ∃ d, p.findProc? q.decl.name = some d ∧ Rescoped d q

private theorem Projection.lookup (map_ : Projection p g) (hit : p.findProc? n = some a)
    (exists_ : (g.findProc? n).isSome) :
    ∃ b, g.findProc? n = some b ∧ b.decl.capabilities = a.decl.capabilities := by
  obtain ⟨b,get⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨mem,name⟩ := findDecl?_member get
  obtain ⟨_,seen,same⟩ := map_ _ mem
  rw [name,hit] at seen
  cases Option.some.inj seen
  exact ⟨b,get,(profile same).2.1⟩

def linked (p : Checked) (q : CheckedProc) (pc : Nat) : Instr → Bool
  | .step (.call n ..) .. => (p.findProc? n).isSome
  | .step .joinStart .. => (Parallel.site q pc).toOption.all fun s =>
    (p.findProc? s.left.name).isSome && (p.findProc? s.right.name).isSome
  | _ => true

def Connected (p : Checked) (q : CheckedProc) := ∀ x ∈ q.code.toList.zipIdx, linked p q x.2 x.1

instance : Decidable (Connected p q) := by unfold Connected; infer_instance

private theorem Projection.fork (map_ : Projection p graph) (ok : Fork p q held site s)
    (left : (graph.findProc? site.left.name).isSome) (right : (graph.findProc? site.right.name).isSome) :
    Fork graph q held site s := by
  obtain ⟨a,one,b,two,both⟩ := ok
  obtain ⟨c,found,first⟩ := map_.lookup one left
  obtain ⟨d,hit,second⟩ := map_.lookup two right
  refine ⟨c,found,d,hit,?_⟩
  simpa only [exits,first,second] using both

private theorem Projection.step (map_ : Projection p graph) (ok : Authorized p q pc held faulty s ins)
    (inner : linked graph q pc ins) : Authorized graph q pc held faulty s ins := by
  cases ins <;> try exact ok
  rename_i op y n
  cases op <;> try exact ok
  case call name ts ids ws =>
    obtain ⟨a,get,checked⟩ := ok
    obtain ⟨b,found,same⟩ := map_.lookup get inner
    refine ⟨b,found,?_⟩
    simpa only [exits,same] using checked
  case joinStart =>
    obtain ⟨site,found,checked⟩ := ok
    simp only [linked,found,Option.all_some,Bool.and_eq_true] at inner
    exact ⟨site,found,map_.fork checked inner.1 inner.2⟩

theorem Projection.active (map_ : Projection p graph) (ok : Protocols p a held f)
    (worker : Rescoped a q) (connected : ∀ (pc : Nat) ins g, q.code[pc]? = some ins → held[pc]? = some g → linked graph q pc ins) :
    Protocols graph q held f := by
  obtain ⟨header,start,rows⟩ := remap worker ok
  refine ⟨header,start,fun pc hi s on => ?_⟩
  obtain ⟨ins,found,good⟩ := rows pc hi s on
  exact ⟨ins,found,map_.step good (connected pc ins s found (Option.mem_toList.mp on))⟩

theorem Projection.protocols (map_ : Projection p graph) (ok : Protocols p a held f)
    (worker : Rescoped a q) (connections : Connected graph q) : Protocols graph q held f :=
  map_.active ok worker (fun pc ins _ found _=>connections (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using found)))

private theorem Projection.scheduled (map_ : Projection p graph) (on : scheduled graph) : Capabilities.scheduled p := by
  obtain ⟨q,mem,yes⟩ := List.any_eq_true.mp on
  obtain ⟨_,found,same⟩ := map_ q mem
  exact List.any_eq_true.mpr ⟨_,(findDecl?_member found).1,(profile same).2.2.2 ▸ yes⟩

private theorem Projection.covers (map_ : Projection p graph) (hit : p.faultingProcs = .ok names)
    (seen : ∀ q ∈ graph.procs, visible q) : ∀ n ∈ Typing.Faults.potential graph, n ∈ Std.HashSet.ofList names := by
  apply Typing.Faults.potential_least
  intro q mem
  obtain ⟨_,found,same⟩ := map_ q mem
  exact events same (covers_visible hit (findDecl?_member found).1 ((profile same).2.2.1 ▸ seen _ mem))

def Source (graph : Checked) := ∃ p, check p = .ok () ∧ Projection p graph

theorem Source.admitted (accept : Vive.Core.check input = .ok p) : Source p :=
  ⟨p,Capabilities.admitted accept,fun _ mem => ⟨_,findDecl?_named (check_unique accept) mem,.same⟩⟩

theorem Source.rechecked {image : KeyLower.ConcreteImage} (accept : image.recheck = .ok p) : Source p :=
  ⟨p,Capabilities.rechecked accept,fun _ mem => ⟨_,findDecl?_named (image.recheck_unique accept) mem,.same⟩⟩

theorem Source.pruned {image : KeyLower.ConcreteImage} (accept : image.recheck = .ok p) (keep : KeyLower.Pruned p graph) :
    Source graph := by
  refine ⟨p,Capabilities.rechecked accept,fun q mem => ?_⟩
  obtain ⟨a,member,same⟩ := keep.worker mem
  rw [(profile same).1]
  exact ⟨a,findDecl?_named (image.recheck_unique accept) member,same⟩

theorem Source.selected (src : Source p) (sub : graph.procs ⊆ p.procs) : Source graph := by
  obtain ⟨old,run,map_⟩ := src
  exact ⟨old,run,fun q mem => map_ q (sub mem)⟩

/-- Syntactic conditions for transferring the admitted grants. -/
def Supported (p : Checked) :=
  Typing.protocols p = false ∨ Neutral p ∨ (scheduled p ∧ ∀ q ∈ p.procs, visible q ∧ Connected p q)

instance : Decidable (Supported p) := by unfold Supported; infer_instance

theorem Source.grants (src : Source graph) (yes : Supported graph) (on : Typing.protocols graph) :
    ∀ q ∈ graph.procs, ∃ held, Protocols graph q held (Typing.Faults.potential graph) := by
  rcases yes with no | neutral | ⟨enabled,links⟩
  · rw [no] at on
    contradiction
  · exact fun _ mem => neutral.protocols mem
  obtain ⟨base,checked,map_⟩ := src
  obtain ⟨faults,s⟩ := solved checked (map_.scheduled enabled)
  have limit := map_.covers s.names (fun _ h => (links _ h).1)
  intro q mem
  obtain ⟨from_,here,shape⟩ := map_ q mem
  obtain ⟨holds,_,ok,_⟩ := s.grants (findDecl?_member here).1
  exact ⟨holds,Typing.Faults.narrower_grants limit (map_.protocols ok shape (links _ mem).2)⟩

end Vive.Core.Capabilities
