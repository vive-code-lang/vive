-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Instances
import ViveProofs.Typing.Producer.Protocol.Renaming
import ViveProofs.Typing.Producer.Protocol.InstanceKey
import Vive.Core.Disposal.Issued
import Vive.Core.KeyLower.Defaults

/-! The safety checker gives each concrete instance a fresh name. Equality of two worker calls after this rewrite reflects equality of both original type tuples. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open AdmissionInstances (nameInstances bindCalls dispatchFor Aliases)
open KeyLower

def Plain (p : Checked) (name : String) := p.methods.lookup name = none ∨ p.methods.lookup name = some {hasDefault := false}

theorem unbound (no : p.methods.Unbound) (n : String) : Plain p n := by
  cases h : p.methods.lookup n with
  | none => exact Or.inl h
  | some decl =>
    right
    obtain ⟨before,after,list,_⟩ := List.lookup_eq_some_iff.mp h
    have value : decl = {hasDefault := false} := no (n,decl) (by rw [list]; simp)
    rw [h,value]

def Stable (p : Checked) (q : CheckedProc) :=
  ∀ {pc : Nat} {n ts args ws y z}, q.code[pc]? = some (.step (.call n ts args ws) y z) →
    (p.findProc? n).isSome ∧ Plain p n

def namedAs (xs : List (ProcInstance × String)) (key : ProcInstance) :=
  (Aliases.index xs).rename key

private theorem owner {xs : List (ProcInstance × String)} (one : (i,n) ∈ xs) (two : (j,n) ∈ xs) (un : (xs.map Prod.snd).Nodup) : i = j := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨apart,tail_⟩ := List.nodup_cons.mp un
    rcases List.mem_cons.mp one with rfl|tail1 <;> rcases List.mem_cons.mp two with head_|tail2
    · exact (Prod.mk.inj head_).1.symm
    · exact (apart (List.mem_map.mpr ⟨_,tail2,rfl⟩)).elim
    · subst a
      exact (apart (List.mem_map.mpr ⟨(i,n),tail1,rfl⟩)).elim
    · exact ih tail1 tail2 tail_

theorem reflects {p : Checked} (hi : i.name ∈ p.procs.map (·.decl.name)) (hj : j.name ∈ p.procs.map (·.decl.name))
    (eq : namedAs (nameInstances p all) i = namedAs (nameInstances p all) j) : i = j := by
  obtain ⟨un,apart⟩ := Disposal.nameInstances_symbols p all
  let index := Aliases.index (nameInstances p all)
  have fresh {k n} (ran : index.lookup k = some n) : n ∉ p.procs.map (·.decl.name) := by
    obtain ⟨u,hit,_⟩ := Aliases.index_witness ran
    exact apart n (List.mem_map.mpr ⟨_,hit,rfl⟩)
  change index.rename i = index.rename j at eq
  unfold Aliases.rename at eq
  cases a : index.lookup i <;> cases b : index.lookup j <;> simp only [a,b,Option.elim] at eq
  · exact eq
  · subst i; exact (fresh b hi).elim
  · subst j; exact (fresh a hj).elim
  · cases (ProcInstance.mk.inj eq).1
    obtain ⟨u,one,left⟩ := Aliases.index_witness a
    obtain ⟨v,two,right⟩ := Aliases.index_witness b
    apply AdmissionInstances.canonical_reflects _ (ProcInstance.mk.inj eq).2
    rw [←left,←right,owner one two un]

private theorem whole (stable : Stable p q) (used : WholeCall q i) : i.name ∈ p.procs.map (·.decl.name) := by
  obtain ⟨pc,_,_,_,read_⟩ := used
  unfold Parallel.callAt at read_
  split at read_ <;> try contradiction
  rename_i n ts args y z fetch
  have name := (Prod.mk.inj (Except.ok.inj read_)).1
  obtain ⟨d,at_⟩ := Option.isSome_iff_exists.mp (stable fetch).1
  obtain ⟨member,named_⟩ := findDecl?_member at_
  exact List.mem_map.mpr ⟨d,member,named_.trans name⟩

theorem Stable.distinct (ok : Stable p q) (all : List ProcInstance) :
    Distinct (namedAs (nameInstances p all)) q :=
  fun one two eq => reflects (whole ok one) (whole ok two) eq

private theorem family : (show ProcedureBindings from {hasDefault := false}).familyTarget? ts = none := by
  cases ts <;> try rfl
  rename_i t _
  cases t <;> rfl

private theorem receiver : (show ProcedureBindings from {hasDefault := false}).receiverTarget? ts = none := by
  cases ts <;> rfl

private theorem call (plain : Plain p n) : AdmissionInstances.calls p.methods (Aliases.index xs) []
    (.step (.call n ts args ws) y z) symbolic = label (namedAs xs) (.step (.call n ts args ws) y z) := by
  rcases plain with none_ | empty_ <;> cases symbolic <;>
    simp [AdmissionInstances.calls,AdmissionInstances.callTarget,AdmissionInstances.fixedChoice,AdmissionInstances.Aliases.rename,ProcInstance.ofCall_empty,
      ProcedureBindings.choose,ProcedureBindings.fixedReceiver?,Vive.Analysis.Associations.ofList, *,family,receiver,label,namedAs]

theorem Stable.bind (ok : Stable p q) (all : List ProcInstance) :
    Renamed (namedAs (nameInstances p all)) q (bindCalls (dispatchFor p (nameInstances p all)) [] q) := by
  let f := fun ins => AdmissionInstances.calls p.methods (Aliases.index (nameInstances p all)) [] ins (!q.decl.params.isEmpty)
  let g := label (namedAs (nameInstances p all))
  have invariant {pc : Nat} {ins} (fetch : q.code[pc]? = some ins) : f ins = g ins := by
    cases ins <;> try rfl
    rename_i op y z
    cases op <;> try rfl
    case call => exact call (ok fetch).2
  have agree : q.code.map f = q.code.map g := by
    apply Array.ext
    · simp
    intro i _ hi
    rw [Array.getElem_map,Array.getElem_map]
    exact invariant (getElem?_pos q.code i (by simpa using hi))
  refine ⟨?_,rfl⟩
  intro pc
  obtain ⟨r,_,same⟩ := AdmissionInstances.bindCalls_typed_reads (dispatchFor p (nameInstances p all)) [] q pc
  change _ = (q.code.map f)[pc]?.map r.instruction at same
  rw [agree] at same
  exact ⟨r,same⟩

private def Reachable (p safety : Checked) :=
  ∀ q ∈ p.procs, Stable p q → ∃ at_ ∈ safety.procs, Gates at_ → Gates q

private theorem retains (p : Checked) : Reachable p p := fun q mem _ => ⟨q,mem,id⟩

private theorem uses {p safe : Checked}
    (prepared : AdmissionInstances.prepare p instances sources = .ok (safe,visits,origins)) : Reachable p safe := by
  unfold AdmissionInstances.prepare at prepared
  dsimp only at prepared
  split at prepared
  · have eq := (Prod.mk.inj (Except.ok.inj prepared)).1
    rw [←eq]; exact retains p
  simp only [pure_bind] at prepared
  obtain ⟨more,_,issued⟩ := Result.bind_ok prepared
  cases h : more.unzip
  rw [h] at issued
  have eq := (Prod.mk.inj (Except.ok.inj issued)).1
  rw [←eq]
  intro q mem no
  exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩),fun gates => (Stable.bind no instances).gates (Stable.distinct no instances) gates⟩

private theorem transported (ok : Admission.Safety unit safety visits) : Reachable unit.checked safety := by
  obtain ⟨xs,_,carry⟩ := ok
  split at carry
  · obtain ⟨_,prep⟩ := carry; exact uses prep
  rw [carry.1]; exact retains _

theorem safe_gates (stages : ∃ unit safety visits, unit.checked = p ∧ Admission.Safety unit safety visits ∧
      Admission.Authorized safety visits []) (mem : q ∈ p.procs) (stable : Stable p q) : Gates q := by
  obtain ⟨unit,safe,visits,rfl,path,table,_,inferred⟩ := stages
  obtain ⟨proc,seen,back⟩ := transported path q mem stable
  apply back
  intro i y n hit
  obtain ⟨used,_⟩ := inferred (enabled seen hit)
  exact used.gate_site seen hit

end ViveProofs.Typing.Producer.Protocol
