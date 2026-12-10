-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Grants
import ViveProofs.Typing.Allocation
import Vive.Compiler.Package.Workers

/-! Worker renaming and archive reopening preserve the feasible control
    flow, ordered typed calls and local ABI requirements. Renaming also
    preserves the exact allocation of every operand. -/
namespace ViveProofs.Packages.Rebase
open Vive.Core Vive.Compiler.Package
open ViveProofs.Typing

variable (f : String → String) (sigs : SSA.Signatures) (q : CheckedProc)

theorem allocates : Allocation.Allocates (q.code.map (renameCall f)) (renameWorker f sigs q).code := by
  rw [renameWorker_code]
  intro pc
  refine ⟨⟨id,id⟩,?_⟩
  have slot : (ReadMap.mk id id).operand = fun _ => id := by funext r i; cases r <;> rfl
  have arg : (ReadMap.mk id id).argument = id := by funext a; cases a <;> rfl
  cases (q.code.map (renameCall f))[pc]? <;> try rfl
  rename_i ins
  cases ins <;> simp [ReadMap.instruction,ReadMap.operation,slot,arg,Operation.mapOperands_identity]

/-- Both relabeling workers and reopening their archived frames preserve
    the declaration and allow only an allocation of the renamed reads. -/
structure Mapping (f : String → String) (q after : CheckedProc) : Prop where
  decl : after.decl = workerDecl f q
  frame : Allocation.Allocates (q.code.map (renameCall f)) after.code

theorem worker : Mapping f q (renameWorker f sigs q) := ⟨rfl,allocates f sigs q⟩

theorem Mapping.size {f q after} (m : Mapping f q after) : after.code.size = q.code.size := by
  simpa using m.frame.size

theorem Mapping.fetch {f q after} (m : Mapping f q after) (pc : Nat) : ∃ r : ReadMap,
    after.code[pc]! = r.instruction (renameCall f q.code[pc]!) := by
  obtain ⟨r,eq⟩ := m.frame pc
  rw [Array.getElem?_map] at eq
  by_cases bound : pc < q.code.size
  · have same : pc < after.code.size := by rw [m.size]; exact bound
    rw [getElem!_pos q.code pc bound, getElem!_pos after.code pc same]
    exact ⟨r,by simpa [bound,same] using eq⟩
  · have same : ¬ pc < after.code.size := by rw [m.size]; exact bound
    rw [getElem!_neg q.code pc bound, getElem!_neg after.code pc same]
    exact ⟨⟨id,id⟩,rfl⟩

private theorem rename_edges (ins : Instr) : Instr.successors (renameCall f ins) = ins.successors := by
  unfold renameCall
  split <;> rfl

theorem Mapping.edges {f q after} (m : Mapping f q after) (pc : Nat) :
    Instr.successors after.code[pc]! = Instr.successors q.code[pc]! := by
  obtain ⟨r,same⟩ := m.fetch pc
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

private theorem Mapping.targets {f q after} (m : Mapping f q after) (live : Array Bool) :
    ProcFlow.selectLive after.code live (fun i _ => target i) =
      (ProcFlow.selectLive q.code live (fun i _ => target i)).map (rename f) := by
  rw [ProcFlow.selectLive_eq,ProcFlow.selectLive_eq,List.map_filterMap]
  congr 1
  funext pc
  obtain ⟨r,eq⟩ := m.fetch pc
  simp only [eq,target_eq]
  split <;> rfl

private def translate (x : ProcFlow) := {x with calls := x.calls.map (rename f)}

theorem Mapping.flow {f q after} (m : Mapping f q after) :
    ProcFlow.ofCode after.code = (ProcFlow.ofCode q.code).map (translate f) := by
  have same : (fun pc => Instr.successors after.code[pc]!) =
      (fun pc : Nat => Instr.successors q.code[pc]!) := funext m.edges
  unfold ProcFlow.ofCode
  rw [m.size,same]
  cases Vive.ControlFlow.reachable q.code.size (fun pc => Instr.successors q.code[pc]!)
  · rfl
  · rename_i mask
    have picked := m.targets mask
    change Except.ok (ProcFlow.mk mask (ProcFlow.selectLive _ _ (fun i _ => target i)) (mask.all id)) =
      Except.ok (ProcFlow.mk mask ((ProcFlow.selectLive _ _ (fun i _ => target i)).map (rename f)) (mask.all id))
    rw [picked]

theorem Mapping.callback {f q after} (m : Mapping f q after) (driver : ¬q.LocalBody) :
    after.decl.callback = q.decl.callback.map (rename f) := by
  have mode : (q.decl.nativeLeaf.isSome || q.decl.isMethod) := by
    cases l : q.decl.nativeLeaf <;> cases m : q.decl.isMethod <;> simp_all [CheckedProc.LocalBody]
  simp only [m.decl,workerDecl,mode,if_true]

theorem Mapping.sites {f q after} (m : Mapping f q after) : after.callSites = q.callSites.map (List.map (rename f)) := by
  have same : after.LocalBody = q.LocalBody := by
    unfold CheckedProc.LocalBody
    rw [m.decl]
    rfl
  by_cases local_ : q.LocalBody
  · unfold CheckedProc.callSites
    rw [after.bodyFlow_local (by rwa [same]),q.bodyFlow_local local_,m.flow]
    cases ProcFlow.ofCode q.code <;> rfl
  · unfold CheckedProc.callSites
    rw [after.bodyFlow_callback (by rwa [same]),q.bodyFlow_callback local_]
    rw [m.callback local_]
    change Except.ok ((q.decl.callback.map (rename f)).toList) = Except.ok (q.decl.callback.toList.map (rename f))
    cases q.decl.callback <;> rfl

theorem Mapping.gather {f q after} (m : Mapping f q after) (take : Instr → α)
    (stable : ∀ r : ReadMap, ∀ ins, take (r.instruction (renameCall f ins)) = take ins) :
    after.code.map take = q.code.map take := by
  apply Array.ext
  · simp [m.size]
  · intro pc a b
    obtain ⟨r,hit⟩ := m.fetch pc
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

theorem Mapping.parallel {f q after} (m : Mapping f q after) : Parallel.hasGate after = Parallel.hasGate q := by
  have eq := congrArg (fun xs : Array Bool => xs.any id) (m.gather gate (gate_kept f))
  change after.code.any gate = q.code.any gate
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

theorem Mapping.localFlags_eq {f q after} (m : Mapping f q after) : localFlags after = localFlags q := by
  rw [flags,flags,m.parallel,m.decl,show (workerDecl f q).args = q.decl.args from rfl]
  rw [m.gather _ (flag_kept f _)]
  rfl

theorem size : (renameWorker f sigs q).code.size = q.code.size :=
  (worker f sigs q).size

theorem flow : ProcFlow.ofCode (renameWorker f sigs q).code = (ProcFlow.ofCode q.code).map (translate f) :=
  (worker f sigs q).flow

theorem sites : (renameWorker f sigs q).callSites = q.callSites.map (List.map (rename f)) :=
  (worker f sigs q).sites

theorem calls_eq : calls (renameWorker f sigs q) = (calls q).map f := by
  unfold calls
  rw [sites]
  cases q.callSites <;> simp [Except.map,Except.toOption,Function.comp_def]

theorem gather (take : Instr → α)
    (stable : ∀ r : ReadMap, ∀ ins, take (r.instruction (renameCall f ins)) = take ins) :
    (renameWorker f sigs q).code.map take = q.code.map take :=
  (worker f sigs q).gather take stable

theorem localFlags_eq : localFlags (renameWorker f sigs q) = localFlags q :=
  (worker f sigs q).localFlags_eq

/-- Read a dependency in the input graph, relabelling its endpoints
    with their installed identities. -/
def Uses (p : Checked) (src dst : String) := ∃ a b, f a = src ∧ f b = dst ∧ Environment.Calls p a b

def Via (p : Checked) (bit : Nat) (src dst : String) :=
  ∃ a b, f a = src ∧ f b = dst ∧ Environment.Via p bit a b

def Flag (p : Checked) (n : String) (bit : Nat) :=
  Dependencies.Inherits (Via f p bit)
    (fun k => ∃ q, p.procs.reverse.find? (fun r => f r.decl.name == k) = some q ∧ Environment.Local p q bit) n

def origins (p : Checked) : Symbols CheckedProc where
  name q := f q.decl.name
  calls q c := ∃ b, f b = c ∧ q.callSites.isOk ∧ ∃ ts, q.Invokes b ts
  offers q k := Grants.Direct p q k

/-- Call targets are renamed. Record hooks retain their bound worker names. -/
def GrantEdge (p : Checked) (src dst : String) :=
  Uses f p src dst ∨ ∃ q ∈ p.procs, f q.decl.name = src ∧ Grants.Cleanup p q dst

def Grant (p : Checked) (n k : String) :=
  Dependencies.Inherits (GrantEdge f p) ((origins f p).Offers p.procs k) n

variable (idx : WorkerIndex) (p : Checked)

def body : CheckedProc → CheckedProc := renameWorker idx.change (idx.signatures p)

theorem bodies : (idx.rename p).procs = p.procs.map (body idx p) := rfl

theorem via (bit src dst) : Environment.Via (idx.rename p) bit src dst ↔ Via idx.change p bit src dst := by
  constructor
  · rintro ⟨q,m,name,pass,hit⟩
    rw [bodies] at m
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
    have picked := (Environment.calls_iff _ _).mpr hit
    rw [body,calls_eq] at picked
    obtain ⟨b,call,eq⟩ := List.mem_map.mp picked
    exact ⟨s.decl.name,b,name,eq,s,hs,rfl,pass,(Environment.calls_iff _ _).mp call⟩
  · rintro ⟨_,b,rfl,rfl,q,m,rfl,pass,req⟩
    refine ⟨body idx p q,List.mem_map.mpr ⟨q,m,rfl⟩,rfl,pass,?_⟩
    rw [←Environment.calls_iff,body,calls_eq]
    exact List.mem_map.mpr ⟨b,(Environment.calls_iff _ _).mpr req,rfl⟩

theorem uses (src dst) : Environment.Calls (idx.rename p) src dst ↔ Uses idx.change p src dst := by
  simpa [Via,Uses,Environment.Calls,Environment.Via,Environment.Carries] using via idx p 0 src dst

open CallEnvironment in
private theorem releaseAt_kept (slots : Array Bool) (cu : Cleanup) (pc : Nat) (ins : Instr) :
    releasesAt slots cu pc (renameCall f ins) = releasesAt slots cu pc ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> rfl

open CallEnvironment in
private theorem releases_kept (affects : Ty → Bool) :
    releases (renameWorker f sigs q) affects = releases q affects := by
  let slots := q.decl.slots.toArray.map fun s => affects s.ty
  have atPC : (fun pc => releasesAt slots q.cleanup pc (q.code.map (renameCall f))[pc]!) =
      (fun pc => releasesAt slots q.cleanup pc q.code[pc]!) := by
    funext pc
    by_cases h : pc < q.code.size
    · have mapped : pc < (q.code.map (renameCall f)).size := by simpa only [Array.size_map] using h
      rw [getElem!_pos _ pc mapped, getElem!_pos _ pc h, Array.getElem_map, releaseAt_kept]
    · have mapped : ¬pc < (q.code.map (renameCall f)).size := by simpa only [Array.size_map] using h
      rw [getElem!_neg _ pc mapped, getElem!_neg _ pc h]
  unfold releases
  rw [renameWorker_code, Array.size_map]
  change (slots.contains true && (List.range q.code.size).any
    (fun pc => releasesAt slots q.cleanup pc (q.code.map (renameCall f))[pc]!)) = _
  rw [atPC]

open CallEnvironment in
private theorem dropTypes_kept : graphDrops (idx.rename p) = graphDrops p := by
  unfold graphDrops
  rw [bodies, List.flatMap_map]
  rfl

open CallEnvironment in
private theorem release_kept : releaseEffect (graphDrops (idx.rename p)) (body idx p q) =
    releaseEffect (graphDrops p) q := by
  rw [dropTypes_kept]
  unfold releaseEffect body
  cases graphDrops p <;> simp [releases_kept]

private theorem localFlag (n : String) (bit : Nat) :
    (∃ q, (idx.rename p).procs.reverse.find? (·.decl.name == n) = some q ∧ Environment.Local (idx.rename p) q bit) ↔
    (∃ s, p.procs.reverse.find? (fun q => idx.change q.decl.name == n) = some s ∧ Environment.Local p s bit) := by
  rw [bodies,←List.map_reverse,List.find?_map]
  let pick := p.procs.reverse.find? (fun q => idx.change q.decl.name == n)
  change (∃ q, pick.map (body idx p) = some q ∧ _) ↔ ∃ s, pick = some s ∧ _
  cases pick <;> simp [Environment.Local,release_kept,←Environment.local_iff]
  simp [body,localFlags_eq]

theorem flag_iff (n bit) :
    Environment.Requires (idx.rename p) n bit ↔ Flag idx.change p n bit :=
  Dependencies.Inherits.congr (via idx p bit) fun k => localFlag idx p k bit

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

theorem grantEdge (src dst) : (Grants.sources (idx.rename p)).From (idx.rename p).procs src dst ↔
    GrantEdge idx.change p src dst := by
  rw [GrantEdge,←uses]
  simp only [Symbols.From,Grants.sources,Environment.Calls,and_or_left,exists_or]
  apply or_congr Iff.rfl
  rw [bodies]
  constructor
  · rintro ⟨_,m,eq,hit⟩
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp m
    exact ⟨q,member,eq,hit⟩
  · rintro ⟨q,m,eq,hit⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,eq,hit⟩

theorem grant_iff (n k) :
    Grants.Requires (idx.rename p) n k ↔ Grant idx.change p n k :=
  Dependencies.Inherits.congr (grantEdge idx p) fun l => localGrant idx p l k

end ViveProofs.Packages.Rebase
