-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Grants
import ViveProofs.Typing.Allocation
import Vive.Compiler.Package.Workers

/-! Rebasing changes the names at call sites and rebuilds SSA with the
    new signatures. The feasible control flow, ordered typed calls and
    local ABI requirements remain tied to the original worker. -/
namespace ViveProofs.Packages.Rebase
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing

variable (f : String → String) (sigs : SSA.Signatures) (q : CheckedProc)

theorem allocates : Allocation.Allocates (q.code.map (renameCall f)) (renameWorker f sigs q).code :=
  Allocation.built _ _ _ _

theorem size : (renameWorker f sigs q).code.size = q.code.size := by
  simpa using (allocates f sigs q).size

theorem fetch (pc : Nat) : ∃ r : ReadMap,
    (renameWorker f sigs q).code[pc]! = r.instruction (renameCall f q.code[pc]!) := by
  obtain ⟨r,eq⟩ := allocates f sigs q pc
  rw [Array.getElem?_map] at eq
  by_cases bound : pc < q.code.size
  · have same : pc < (renameWorker f sigs q).code.size := by rw [size]; exact bound
    rw [getElem!_pos q.code pc bound, getElem!_pos (renameWorker f sigs q).code pc same]
    exact ⟨r,by simpa [bound,same] using eq⟩
  · have same : ¬ pc < (renameWorker f sigs q).code.size := by rw [size]; exact bound
    rw [getElem!_neg q.code pc bound, getElem!_neg (renameWorker f sigs q).code pc same]
    exact ⟨⟨id,id⟩,rfl⟩

private theorem rename_edges (ins : Instr) : (renameCall f ins).successors = ins.successors := by
  unfold renameCall
  split <;> rfl

theorem edges (pc : Nat) :
    Instr.successors (renameWorker f sigs q).code[pc]! = Instr.successors q.code[pc]! := by
  obtain ⟨r,same⟩ := fetch f sigs q pc
  rw [same,Allocation.successors_eq,rename_edges]

abbrev rename (site : String × List Ty) := (f site.1,site.2)

private def target : Instr → Option (String × List Ty)
  | .step (.call n ts ..) .. => some (n,ts)
  | _ => none

private theorem target_eq (r : ReadMap) (ins : Instr) :
    target (r.instruction (renameCall f ins)) = (target ins).map (rename f) := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl

private theorem targets (live : Array Bool) :
    ProcFlow.selectLive (renameWorker f sigs q).code live (fun i _ => target i) =
      (ProcFlow.selectLive q.code live (fun i _ => target i)).map (rename f) := by
  rw [ProcFlow.selectLive_eq,ProcFlow.selectLive_eq,List.map_filterMap]
  congr 1
  funext pc
  obtain ⟨r,eq⟩ := fetch f sigs q pc
  simp only [eq,target_eq]
  split <;> rfl

private def translate (x : ProcFlow) := {x with calls := x.calls.map (rename f)}

theorem flow : ProcFlow.ofCode (renameWorker f sigs q).code = (ProcFlow.ofCode q.code).map (translate f) := by
  have same : (fun pc => Instr.successors (renameWorker f sigs q).code[pc]!) =
      (fun pc : Nat => Instr.successors q.code[pc]!) := funext (edges f sigs q)
  unfold ProcFlow.ofCode
  rw [size,same]
  cases Vive.ControlFlow.reachable q.code.size (fun pc => Instr.successors q.code[pc]!)
  · rfl
  · rename_i mask
    have picked := targets f sigs q mask
    change Except.ok (ProcFlow.mk mask (ProcFlow.selectLive _ _ (fun i _ => target i)) (mask.all id)) =
      Except.ok (ProcFlow.mk mask ((ProcFlow.selectLive _ _ (fun i _ => target i)).map (rename f)) (mask.all id))
    rw [picked]

theorem callback (driver : ¬q.LocalBody) :
    (renameWorker f sigs q).decl.callback = q.decl.callback.map (rename f) := by
  have mode : (q.decl.nativeLeaf.isSome || q.decl.isMethod) := by
    cases l : q.decl.nativeLeaf <;> cases m : q.decl.isMethod <;> simp_all [CheckedProc.LocalBody]
  simp only [renameWorker,workerDecl,mode,if_true]

theorem sites : (renameWorker f sigs q).callSites = q.callSites.map (List.map (rename f)) := by
  let next := renameWorker f sigs q
  by_cases local_ : q.LocalBody
  · have local' : next.LocalBody := local_
    unfold CheckedProc.callSites
    rw [next.bodyFlow_local local',q.bodyFlow_local local_,flow]
    cases ProcFlow.ofCode q.code <;> rfl
  · have non : ¬next.LocalBody := local_
    unfold CheckedProc.callSites
    rw [next.bodyFlow_callback non,q.bodyFlow_callback local_]
    rw [show next.decl.callback = _ from callback f sigs q local_]
    change Except.ok ((q.decl.callback.map (rename f)).toList) = Except.ok (q.decl.callback.toList.map (rename f))
    cases q.decl.callback <;> rfl

theorem calls_eq : calls (renameWorker f sigs q) = (calls q).map f := by
  unfold calls
  rw [sites]
  cases q.callSites <;> simp [Except.map,Except.toOption,Function.comp_def]

theorem gather (take : Instr → α)
    (stable : ∀ r : ReadMap, ∀ ins, take (r.instruction (renameCall f ins)) = take ins) :
    (renameWorker f sigs q).code.map take = q.code.map take := by
  apply Array.ext
  · simp [size]
  · intro pc a b
    obtain ⟨r,hit⟩ := fetch f sigs q pc
    simp only [Array.size_map] at a b
    rw [getElem!_pos _ pc a,getElem!_pos _ pc b] at hit
    simp only [Array.getElem_map,hit,stable]

private def gate (ins : Instr) := ins matches .step .joinStart ..

private theorem gate_kept (r : ReadMap) (ins : Instr) :
    gate (r.instruction (renameCall f ins)) = gate ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl

theorem parallel : Parallel.hasGate (renameWorker f sigs q) = Parallel.hasGate q := by
  have eq := congrArg (fun xs : Array Bool => xs.any id) (gather f sigs q gate (gate_kept f))
  change (renameWorker f sigs q).code.any gate = q.code.any gate
  simpa [Array.any_map] using eq

private theorem flag_kept (arity : Nat) (r : ReadMap) (ins : Instr) :
    instructionFlag arity (r.instruction (renameCall f ins)) = instructionFlag arity ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
  case scalar _ op => cases op <;> rfl

private def combine (mask bit : Nat) := if bit == 0 then mask else mask ||| bit

private theorem flags : localFlags q =
    (q.code.map (instructionFlag q.decl.args.length)).foldl combine
      ((if Parallel.hasGate q || q.decl.threadSafeForeign then 4 else 0) ||| providerFlags q.decl.nativeLeaf) := by
  rw [Array.foldl_map]
  rfl

theorem localFlags_eq : localFlags (renameWorker f sigs q) = localFlags q := by
  rw [flags,flags,parallel,show (renameWorker f sigs q).decl.args = q.decl.args from rfl]
  rw [gather f sigs q _ (flag_kept f _)]
  rfl

/-- Read a dependency in the input graph, relabelling its endpoints
    with their installed identities. -/
def Uses (p : Checked) (src dst : String) := ∃ a b, f a = src ∧ f b = dst ∧ Environment.Calls p a b

def Flag (p : Checked) (n : String) (bit : Nat) :=
  Dependencies.Inherits (Uses f p)
    (fun k => ∃ q, p.procs.reverse.find? (fun r => f r.decl.name == k) = some q ∧ Environment.Direct q bit) n

def origins (p : Checked) : Symbols CheckedProc where
  name q := f q.decl.name
  calls q c := ∃ b, f b = c ∧ q.callSites.isOk ∧ ∃ ts, q.Invokes b ts
  offers q k := Grants.Direct p q k

def Grant (p : Checked) (n k : String) :=
  Dependencies.Inherits (Uses f p) ((origins f p).Offers p.procs k) n

variable (idx : WorkerIndex) (p : Checked)

def body : CheckedProc → CheckedProc := renameWorker idx.change (idx.signatures p)

theorem bodies : (idx.rename p).procs = p.procs.map (body idx p) := rfl

theorem uses (src dst) : Environment.Calls (idx.rename p) src dst ↔ Uses idx.change p src dst := by
  constructor
  · rintro ⟨q,m,name,hit⟩
    rw [bodies] at m
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
    have picked := (Environment.calls_iff _ _).mpr hit
    rw [body,calls_eq] at picked
    obtain ⟨b,call,eq⟩ := List.mem_map.mp picked
    exact ⟨s.decl.name,b,name,eq,s,hs,rfl,(Environment.calls_iff _ _).mp call⟩
  · rintro ⟨_,b,rfl,rfl,q,m,rfl,req⟩
    refine ⟨body idx p q,List.mem_map.mpr ⟨q,m,rfl⟩,rfl,?_⟩
    rw [←Environment.calls_iff,body,calls_eq]
    exact List.mem_map.mpr ⟨b,(Environment.calls_iff _ _).mpr req,rfl⟩

private theorem localFlag (n : String) (bit : Nat) :
    (∃ q, (idx.rename p).procs.reverse.find? (·.decl.name == n) = some q ∧ Environment.Direct q bit) ↔
    (∃ s, p.procs.reverse.find? (fun q => idx.change q.decl.name == n) = some s ∧ Environment.Direct s bit) := by
  rw [bodies,←List.map_reverse,List.find?_map]
  let pick := p.procs.reverse.find? (fun q => idx.change q.decl.name == n)
  change (∃ q, pick.map (body idx p) = some q ∧ _) ↔ ∃ s, pick = some s ∧ _
  cases pick <;> simp [←Environment.local_iff,body,localFlags_eq]

theorem flag_iff (n bit) :
    Environment.Requires (idx.rename p) n bit ↔ Flag idx.change p n bit :=
  Dependencies.Inherits.congr (uses idx p) fun k => localFlag idx p k bit

private theorem localGrant (n k : String) :
    (Grants.sources (idx.rename p)).Offers (idx.rename p).procs k n ↔
      (origins idx.change p).Offers p.procs k n := by
  have selected : (Grants.sources (idx.rename p)).pick (idx.rename p).procs n =
      ((origins idx.change p).pick p.procs n).map (body idx p) := by
    unfold Symbols.pick
    rw [bodies,←List.map_reverse,List.find?_map]
    rfl
  unfold Symbols.Offers
  rw [selected]
  cases (origins idx.change p).pick p.procs n <;> simp
  rfl

theorem grant_iff (n k) :
    Grants.Requires (idx.rename p) n k ↔ Grant idx.change p n k :=
  Dependencies.Inherits.congr (uses idx p) fun l => localGrant idx p l k

end ViveProofs.Packages.Rebase
