-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Reuse
import ViveProofs.Typing.Producer.Headers
import Vive.Core.Check.Requirements
import Vive.Core.Requirements.Duties
import ViveProofs.Typing.Producer.CallArity
import ViveProofs.Typing.Allocation
import Vive.Core.Disposal.Issued

/-! Align the unnumbered execution graph with the separate graph used
    during admission to solve logical read-only and method obligations.
    At a retained call, the callee takes no type arguments and has no
    dispatch entry. Extra instances cannot replace that call's name. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open KeyLower AdmissionInstances
open ProcFlow (Visited)

private theorem no_name (p : Checked) (xs : List ProcInstance) (name : String) :
    (nameInstances p xs).lookup ⟨name,[]⟩ = none := by
  cases eq : (nameInstances p xs).lookup ⟨name,[]⟩
  · rfl
  rename_i dst
  obtain ⟨_,_,h,_⟩ := List.lookup_eq_some_iff.mp eq
  have m : (⟨name,[]⟩,dst) ∈ nameInstances p xs := by rw [h]; simp
  have used := List.mem_map_of_mem (f:=Prod.fst) m
  rw [Disposal.nameInstances_keys] at used
  simp at used

def ConcreteCalls (p : Checked) (q : CheckedProc) :=
  ∀ {pc name ts args ws y z}, Visited q.code pc → q.code[pc]? = some (.step (.call name ts args ws) y z) →
    p.methods.lookup name = none ∧ ts = []

theorem concrete_calls (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (targets : Packages.Preparation.Targets g) (member : q ∈ g.procs) :
    ConcreteCalls p q := by
  obtain ⟨_,made⟩ := check_bodies src
  have old := (sourceGraph_workers keep).2.2
  obtain ⟨present,can⟩ := old q member
  intro pc name ts args ws y z visit hit
  have fresh : q.LocalBody := by
    have shape := produced_code made present
    unfold CodeShape at shape
    split at shape
    · rename_i h
      simpa [body,CheckedProc.LocalBody] using h
    simp [Array.isEmpty_iff.mp shape] at hit
  obtain ⟨_,found⟩ := targets q member fresh name ts ⟨pc,_,_,_,_,visit,hit⟩
  obtain ⟨d,read_⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨m,n⟩ := findDecl?_member read_
  obtain ⟨stored,ready⟩ := old _ m
  have params : d.decl.params = [] := by
    simp only [reusableBody,Bool.and_eq_true,List.isEmpty_iff] at ready
    exact ready.1.1.1.1
  have lhs : p.findProc? name = some d := by rw [←n]; exact findDecl?_named (check_unique src) stored
  obtain ⟨callee,got,arity,_⟩ := produced_arity made present hit
  rw [Option.some.inj (got.symm.trans lhs),params] at arity
  exact ⟨reusable_call can hit,List.length_eq_zero_iff.mp arity⟩

private theorem identity (valid : ConcreteCalls p q) (visit : Visited q.code pc) (hit : q.code[pc]? = some ins) :
    calls p.methods (nameInstances p all) [] ins symbolic = ins := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> try rfl
  rename_i name ts args ws
  obtain ⟨method,rfl⟩ := valid visit hit
  simp [calls,MethodTable.target?,method,no_name,actualTypes]

structure Frame (q r : CheckedProc) : Prop where
  decl : q.decl = r.decl
  unwind : q.unwindAt = r.unwindAt
  explicit : q.excludesExplicitFault = r.excludesExplicitFault
  scan : ∀ pc ins, Visited q.code pc → q.code[pc]? = some ins →
    ∃ m : ReadMap, m.Typed q.decl.slots.toArray ∧ r.code[pc]? = some (m.instruction ins)

theorem Frame.bind (valid : ConcreteCalls p q) : Frame q (bindCalls (dispatchFor p (nameInstances p all)) [] q) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro pc ins live hit
  let dispatch := dispatchFor p (nameInstances p all)
  let f := fun i => calls p.methods (nameInstances p all) [] i (!q.decl.params.isEmpty)
  obtain ⟨m,types,at_⟩ := SSA.build_typed_reads q.decl (q.code.map f) dispatch.signatures (fun _ => []) pc
  refine ⟨m,types,?_⟩
  rw [Array.getElem?_map,hit] at at_
  simp only [f,Option.map,identity valid live hit] at at_
  exact at_

private theorem successors (m : ReadMap) (ins : Instr) : Instr.successors (m.instruction ins) = Instr.successors ins := by
  cases ins <;> simp [ReadMap.instruction,Instr.successors,Instr.edges,Allocation.canTakeFailure_eq]

theorem Frame.visit (align : Frame q r) (seen : Visited q.code pc) : Visited r.code pc := by
  induction seen with
  | entry => exact .entry
  | edge live hit next ih =>
    obtain ⟨m,_,read_⟩ := align.scan _ _ live hit
    exact .edge ih read_ (by rwa [successors])

def Matches (g s : Checked) := ∀ q ∈ g.procs, ∃ r, s.findProc? q.decl.name = some r ∧ Frame q r

private theorem unchanged (ins : Instr) : (ReadMap.mk id id).instruction ins = ins := by
  have op_ (op : Op) : (ReadMap.mk id id).operation op = op := by
    have slots : (ReadMap.mk id id).operand = fun _ => id := by funext k; cases k <;> rfl
    have words : (ReadMap.mk id id).argument = id := by funext a; cases a <;> rfl
    simp only [ReadMap.operation,slots,words,Operation.mapOperands_identity]
  cases ins <;> simp [ReadMap.instruction,op_]

theorem Frame.identical (q : CheckedProc) : Frame q q := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact fun _ _ _ hit => ⟨⟨id,id⟩,ReadMap.Typed.identity _,by rwa [unchanged]⟩

private theorem lookup {p s : Checked} {q : CheckedProc} (parts : s.procs = p.procs.map (bindCalls d []) ++ more) (has : p.findProc? q.decl.name = some q) :
    s.findProc? q.decl.name = some (bindCalls d [] q) := by
  change findDecl? s.procs (fun x => x.decl.name) q.decl.name = _
  change findDecl? p.procs (fun x => x.decl.name) q.decl.name = _ at has
  rw [findDecl?_eq,parts,List.find?_append,List.find?_map]
  rw [findDecl?_eq] at has
  have rel : (fun c : CheckedProc => c.decl.name == q.decl.name) ∘ bindCalls d [] = fun c => c.decl.name == q.decl.name := rfl
  rw [rel,has]
  rfl

private theorem prepare {p s : Checked} (loaded : AdmissionInstances.prepare p xs src = .ok (s,visits,ys))
    (q : CheckedProc) (hit : p.findProc? q.decl.name = some q) (calls_ : ConcreteCalls p q) :
    ∃ r, s.findProc? q.decl.name = some r ∧ Frame q r := by
  unfold AdmissionInstances.prepare at loaded
  dsimp only at loaded
  split at loaded
  · have eq := (Prod.mk.inj (Except.ok.inj loaded)).1
    rw [←eq]
    exact ⟨q,hit,Frame.identical q⟩
  simp only [pure_bind] at loaded
  obtain ⟨more,_,issued⟩ := Result.bind_ok loaded
  cases h : more.unzip
  rw [h] at issued
  have eq := (Prod.mk.inj (Except.ok.inj issued)).1
  exact ⟨_,lookup (congrArg Checked.procs eq.symm) hit,Frame.bind calls_⟩

theorem safety {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s visits) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Packages.Preparation.Targets g) : Matches g s := by
  intro q mem
  have hit := (Packages.WorkerLookup.reused keep).2 q mem
  have ok : ConcreteCalls _ q := concrete_calls src keep targets mem
  obtain ⟨_,_,path⟩ := stage
  split at path
  · obtain ⟨_,done⟩ := path
    exact prepare done q hit ok
  rw [path.1]
  exact ⟨q,hit,Frame.identical q⟩

/-- Every call needing disposal in the selected graph is subject to
    the corresponding unconditional or concrete duty in the safety graph. -/
def Guards (g : Checked) (ctx : Requirements.Context) (n : Notes) :=
  ∀ q ∈ g.procs, ∀ pc ins, q.LocalBody → n.active q.decl.name pc → Visited q.code pc → q.code[pc]? = some ins →
    Requirements.Covers ctx q.decl.name (fun name _ => n.faulty.contains name) ins

end ViveProofs.Typing.Producer.SafetyAgreement
