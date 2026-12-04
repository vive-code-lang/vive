-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Inputs

/-! A closed lexical certificate survives any replacement of native
    leaves that preserves its local workers. Every verified call and
    transparent helper still resolves to the same body. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical Lexical.Borrowed

structure Extends (src dst : Checked) : Prop where
  retains : ∀ {n q}, Machine.findProc src n = .ok q → q.decl.nativeLeaf = none → Machine.findProc dst n = .ok q

private theorem select_iff : Machine.findProc p n = .ok q ↔ p.findProc? n = some q := by
  cases h : p.findProc? n <;> simp [-Checked.findProc?_eq,Machine.findProc,h]

def relink (src : Borrowed.Family) (dst : Checked) : Borrowed.Family := {src with graph := dst}

namespace Extends
variable {src : Borrowed.Family} {dst : Checked} (ok : Extends src.graph dst) (closed : src.Closed)
include ok closed

theorem exits (in_ : key ∈ src.members) : Routes.admits src.graph (src.symbol key) = Routes.admits dst (src.symbol key) := by
  obtain ⟨m⟩ := closed key in_
  funext b
  simp [Routes.admits,m.selected,ok.retains m.selected m.internal]

theorem service (d : Borrowed.Definition) : (src.imports d).lookup = ((relink src dst).imports d).lookup := by
  funext req
  cases req <;> try rfl
  rename_i n loans
  cases key : d.resolve n
  · simp [Borrowed.Family.imports,key]
  · rename_i k
    by_cases listed : k ∈ src.members
    · simp [Borrowed.Family.imports,relink,key,listed,Borrowed.Definition.profile,ok.exits closed listed]
    · simp [Borrowed.Family.imports,relink,key,listed]

omit closed in
theorem routes (found : (src.imports d).routes n = some q) : ((relink src dst).imports d).routes n = some q := by
  obtain ⟨hit,other,local_⟩ := Routes.selected found
  change q.decl.name ∉ src.members.map src.symbol at other
  have memo := select_iff.mp (ok.retains hit local_)
  simp [-Checked.findProc?_eq,Borrowed.Family.imports,Borrowed.Family.routes,relink,Routes.fromGraph,memo,local_,other]
  simpa using other

theorem agrees (a : Agreement ((relink src dst).imports d) p policy oracle calls r env probe) :
    Agreement (src.imports d) p policy oracle calls r env probe := by
  have lookup := ok.service closed d
  have monitor := a.signals
  have signal : Listening (src.imports d) p policy oracle calls env probe :=
    ⟨monitor.clear,fun e => monitor.call (lookup ▸ e),monitor.native,monitor.launch,monitor.access,fun h => monitor.routes (ok.routes h)⟩
  exact ⟨fun e => a.exits (lookup ▸ e),a.native,fun h => a.routes (ok.routes h),a.launch,a.controller,a.access,a.runs,
    fun e => a.produce (lookup ▸ e),fun e => a.observe (lookup ▸ e),signal⟩

theorem allows (d : Borrowed.Definition) : (src.imports d).Allows roots = ((relink src dst).imports d).Allows roots := by
  have lookup := ok.service closed d
  funext n args
  apply propext
  constructor
  · intro h
    cases h with
    | call sel args ty => exact .call (lookup ▸ sel) args ty
    | launch => exact .launch
    | access allow bound => exact .access allow bound
    | foreign found _ => cases found
  · intro h
    cases h with
    | call sel args ty => exact .call (lookup.symm ▸ sel) args ty
    | launch => exact .launch
    | access allow bound => exact .access allow bound
    | foreign found _ => cases found

def member (m : Borrowed.Member src n plan) : Borrowed.Member (relink src dst) n plan where
  listed := m.listed
  defn := m.defn
  body := m.body
  proc := m.proc
  selected := ok.retains m.selected m.internal
  internal := m.internal
  valid := by
    refine ⟨m.valid.carriers,m.valid.abi,?_⟩
    intro σ p policy oracle calls r roots probe a
    have h := m.valid.sound σ p policy oracle calls r roots (ok.agrees closed a)
    simp only [Borrowed.Declaration.worker,ok.allows closed] at h
    exact h

theorem family : (relink src dst).Closed := fun n h => by
  obtain ⟨m⟩ := closed n h
  exact ⟨ok.member closed m⟩

end Extends

def transfer (c : Borrowed.Certificate p g name target denials false nominal format) (ok : Extends g dst) :
    Borrowed.Certificate p dst name target denials false nominal format :=
  ⟨c.symbol,c.members,c.plans,c.reserved,ok.member c.closed c.entry,select_iff.mp (ok.retains (select_iff.mpr c.selected) c.entry.internal),ok.family c.closed⟩

end ViveProofs.Expressions.Progress
