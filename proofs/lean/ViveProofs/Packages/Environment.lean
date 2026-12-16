-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Dependencies
import Vive.Compiler.Package.ABI
import Vive.Core.Check.Declared
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Result.Lists
import Vive.Analysis.Reachable

/-! A native worker's calling convention includes its local requirements
    and those inherited along call paths. A driver that supplies default
    floating-point controls discharges just that entry requirement. -/
namespace ViveProofs.Packages.Environment
open Vive.Core Vive.Compiler.Package
open Dependencies (Row)
open ViveProofs.Packages.Dependencies (Inherits bits)

/-- The call search already checked the control-flow graph of this body. -/
def Calls (p : Checked) (src dst : String) : Prop :=
  ∃ q ∈ p.procs, q.decl.name = src ∧ q.callSites.isOk ∧ ∃ types, q.Invokes dst types

theorem calls_iff (q : CheckedProc) (n : String) :
    n ∈ calls q ↔ q.callSites.isOk ∧ ∃ types, q.Invokes n types := by
  unfold calls
  cases e : q.callSites with
  | error => simp [Except.toOption,Except.isOk,Except.toBool]
  | ok xs =>
    simp only [Except.toOption,Option.getD_some,List.mem_map,Except.isOk,Except.toBool,true_and]
    constructor
    · rintro ⟨⟨s,ts⟩,hit,rfl⟩; exact ⟨ts,(CheckedProc.callSites_iff e).mp hit⟩
    · rintro ⟨ts,req⟩; exact ⟨(n,ts),(CheckedProc.callSites_iff e).mpr req,rfl⟩

/-- A native leaf's requirements and potential changes to floating-point controls. -/
def Provider : Option NativeLeaf → Nat → Prop
  | some (.linked w), i => (w.banks ∧ i = 0) ∨ (w.fp ∧ i = 1) ∨ (w.parallel ∧ i = 2) ∨ (w.clobbersFP ∧ i = 4)
  | some (.external _), i | some (.indirect _), i | some (.assembly _), i => i = 4
  | _, _ => False

/-- Instructions contributing bank, floating-environment or frame requirements. -/
def Instruction (arity : Nat) : Instr → Nat → Prop
  | .step op .., i =>
    if BankEffects.needsBank arity true true op then i = 0 else match op with
    | .bank _ | .choice | .protocol _ => i = 3
    | .scalar _ s => s.arithmetic ∧ i = 1
    | _ => False
  | _, _ => False

def Direct (q : CheckedProc) (i : Nat) :=
  ((Parallel.hasGate q ∨ q.decl.threadSafeForeign) ∧ i = 2) ∨ Provider q.decl.nativeLeaf i ∨
    ∃ ins ∈ q.code.toList, Instruction q.decl.args.length ins i

private theorem power (n i : Nat) : (2^n).testBit i ↔ i = n := by simp [Nat.testBit_two_pow,eq_comm]
@[simp] private theorem one (i : Nat) : (1 : Nat).testBit i ↔ i = 0 := power 0 i
@[simp] private theorem two (i : Nat) : (2 : Nat).testBit i ↔ i = 1 := power 1 i
@[simp] private theorem four (i : Nat) : (4 : Nat).testBit i ↔ i = 2 := power 2 i
@[simp] private theorem eight (i : Nat) : (8 : Nat).testBit i ↔ i = 3 := power 3 i
@[simp] private theorem sixteen (i : Nat) : (16 : Nat).testBit i ↔ i = 4 := power 4 i
@[simp] private theorem flagIf (b : Bool) (v i : Nat) : (if b then v else 0).testBit i ↔ b ∧ v.testBit i := by
  cases b <;> simp

theorem provider (leaf : Option NativeLeaf) (i : Nat) : (providerFlags leaf).testBit i ↔ Provider leaf i := by
  cases leaf with
  | none => simp [Provider,providerFlags]
  | some w => cases w <;> simp [Provider,providerFlags,NativeLeaf.clobbersFP,or_assoc]

theorem instruction (a : Nat) (ins : Instr) (i : Nat) :
    (instructionFlag a ins).testBit i ↔ Instruction a ins i := by
  cases ins with
  | step op y n =>
    simp only [Instruction,instructionFlag]
    split
    · simp
    · cases op <;> simp
  | _ => simp [Instruction,instructionFlag]

private theorem collect (xs : List Instr) (a i start : Nat) :
    (xs.foldl (fun mask ins => if instructionFlag a ins == 0 then mask else mask ||| instructionFlag a ins) start).testBit i ↔
      start.testBit i ∨ ∃ ins ∈ xs, Instruction a ins i := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    by_cases zero : instructionFlag a x = 0 <;> simp [zero,←instruction,or_assoc]

theorem local_iff (q : CheckedProc) (i : Nat) : (localFlags q).testBit i ↔ Direct q i := by
  unfold localFlags
  dsimp only
  rw [←Array.foldl_toList,collect]
  simp only [Nat.testBit_or,Bool.or_eq_true,provider,or_assoc]
  split <;> simp_all [Direct]

open Vive.Analysis.Reachable (Reach)

private theorem names_of_visits (xs : List ProcInstance) (acc : Std.HashSet String) (i : ProcInstance)
    (init : acc.contains i.name ∨ i ∈ xs) :
    (xs.foldl (fun (s : Std.HashSet String) j => s.insert j.name) acc).contains i.name := by
  induction xs generalizing acc with
  | nil => simpa using init
  | cons j xs ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,List.mem_cons] at *
    rcases init with prior | rfl | later
    · exact .inl (.inr prior)
    · exact .inl (.inl rfl)
    · exact .inr later

/-- Every concrete path from a lending driver avoids deterministic arithmetic,
    parallel work and providers that can change the controls. -/
theorem lent_controls (checked : CallEnvironment.checkCallbacks p instances = .ok ())
    (driver : d ∈ CallEnvironment.lenders p instances)
    (edge : p.indexedCallees p.proceduresByName d = .ok targets)
    (path : Reach targets (p.indexedCallees p.proceduresByName) i)
    (member : q ∈ p.procs) (name : q.decl.name = i.name) :
    ¬Direct q 1 ∧ ¬Direct q 2 ∧ ¬Direct q 4 := by
  unfold CallEnvironment.checkCallbacks at checked
  dsimp only at checked
  split at checked
  · rename_i empty
    rw [List.isEmpty_iff.mp empty] at driver
    contradiction
  simp only [pure_bind] at checked
  obtain ⟨all,read,done⟩ := Result.bind_ok checked
  obtain ⟨_,listed,same⟩ := Result.mapM_keeps read driver
  cases Except.ok.inj (same.symm.trans edge)
  obtain ⟨visits,ran,rest⟩ := Result.bind_ok done
  obtain ⟨order,found,_,names⟩ := Vive.Analysis.Reachable.foldFromRoots_order ran
  have reached : Reach all.flatten (p.indexedCallees p.proceduresByName) i := by
    clear name
    induction path with
    | root h => exact .root (List.mem_flatten.mpr ⟨_,listed,h⟩)
    | step _ next hit ih => exact .step ih next hit
  have wanted := ((Vive.Analysis.Reachable.reachableFromRoots_exact found).2.1 i).mpr reached
  have seen : visits.value.contains q.decl.name := by
    rw [name,names,List.map_id]
    exact names_of_visits order {} i (.inr wanted)
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  have valid := Result.forM_ok rest member
  simp only [seen,↓reduceIte,CallEnvironment.independentControls,Bool.or_eq_true] at valid
  split at valid
  · contradiction
  rename_i excluded
  simpa only [not_or,and_assoc,local_iff] using excluded

/-- Only a driver with an explicit default-control contract discharges an
    incoming floating-point requirement. Its other effects still propagate. -/
def Carries (q : CheckedProc) (i : Nat) := i ≠ 1 ∨ q.decl.foreignMode.establishesDefault = false

def Via (p : Checked) (i : Nat) (src dst : String) :=
  ∃ q ∈ p.procs, q.decl.name = src ∧ Carries q i ∧ q.callSites.isOk ∧ ∃ types, q.Invokes dst types

/-- A procedure can reach a host both explicitly and by settling an owner. -/
def Local (p : Checked) (q : CheckedProc) (i : Nat) :=
  Direct q i ∨ (CallEnvironment.releaseEffect (DropEffects.index p.records) q ∧ i = 4)

theorem worker_iff (p : Checked) (q : CheckedProc) (i : Nat) :
    (CallEnvironment.workerFlags (DropEffects.index p.records) q).testBit i ↔ Local p q i := by
  simp [Local,CallEnvironment.workerFlags,Nat.testBit_or,local_iff]

/-- Initial flags are read from the last declaration at the symbol. -/
def Origin (p : Checked) (i : Nat) (n : String) :=
  ∃ q, p.procs.reverse.find? (·.decl.name == n) = some q ∧ Local p q i

def Requires (p : Checked) (n : String) (i : Nat) := Inherits (Via p i) (Origin p i) n

private def table (p : Checked) (targets : CheckedProc → List String) (flags : CheckedProc → Nat) :=
  Vive.Compiler.Package.Dependencies.flags.analyze p.procs fun q => ⟨q.decl.name,targets q,flags q⟩

private theorem analyze (ok : ∀ q, (flags q).testBit i ↔ Local p q i)
    (edge : ∀ src dst, (∃ q ∈ p.procs, q.decl.name = src ∧ dst ∈ targets q) ↔ routes src dst) :
    ((table p targets flags).getD n 0).testBit i ↔ Inherits routes (Origin p i) n := by
  let row (q : CheckedProc) : Row Nat := ⟨q.decl.name,targets q,flags q⟩
  have found := bits.analyze p.procs row i n
  simp only [Dependencies.bits_mem] at found
  apply found.trans
  apply Inherits.congr
  · intro src dst
    rw [←edge]
    constructor
    · rintro ⟨r,m,eq,via⟩
      obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
      exact ⟨q,mem,eq,via⟩
    · rintro ⟨q,m,eq,via⟩
      exact ⟨row q,List.mem_map.mpr ⟨q,m,rfl⟩,eq,via⟩
  · intro s
    rw [bits.owns]
    simp only [Dependencies.stored,←List.map_reverse,List.find?_map,Function.comp_def,Dependencies.flags,
      Bool.not_false,Bool.or_true,Bool.and_true,row,Origin]
    cases p.procs.reverse.find? (·.decl.name == s) <;> simp [row,ok]

private abbrev full (p : Checked) := table p calls (CallEnvironment.workerFlags (DropEffects.index p.records))
private abbrev strict (p : Checked) := table p CallEnvironment.entryCallees (fun q => localFlags q &&& 2)

private theorem allPaths (p : Checked) (n : String) (i : Nat) :
    ((full p).getD n 0).testBit i ↔ Inherits (Calls p) (Origin p i) n :=
  analyze (fun q => worker_iff p q i) (by simp [Calls,calls_iff])

private theorem strictPaths (p : Checked) (n : String) :
    ((strict p).getD n 0).testBit 1 ↔ Requires p n 1 := by
  apply analyze
  · simp [Nat.testBit_and,local_iff,Local]
  · have targets (q : CheckedProc) (dst : String) :
        dst ∈ CallEnvironment.entryCallees q ↔ Carries q 1 ∧ dst ∈ calls q := by
      unfold CallEnvironment.entryCallees calls Carries
      cases q.decl.foreignMode.establishesDefault <;> simp
    simp [targets,Via,calls_iff]

theorem unrestricted (all : ∀ q ∈ p.procs, Carries q i) :
    Requires p n i ↔ Inherits (Calls p) (Origin p i) n := by
  apply Inherits.congr _ (fun _ => Iff.rfl)
  intro src dst
  constructor
  · rintro ⟨q,m,rfl,_,call⟩; exact ⟨q,m,rfl,call⟩
  · rintro ⟨q,m,rfl,call⟩; exact ⟨q,m,rfl,all q m,call⟩

private theorem includes (h : Requires p n i) : Inherits (Calls p) (Origin p i) n := by
  induction h with
  | own need => exact .own need
  | call via _ ih => obtain ⟨q,m,rfl,_,hit⟩ := via; exact .call ⟨q,m,rfl,hit⟩ ih

private abbrev clear (strict answer : Std.HashMap String Nat) (q : CheckedProc) :=
  let n := q.decl.name
  let b := answer.getD n 0
  if b.testBit 1 && !(strict.getD n 0).testBit 1 then answer.insert n (b ^^^ 2) else answer

private theorem cleared (s a : Std.HashMap String Nat) (n : String) (i : Nat) (qs : List CheckedProc) :
    ((qs.foldl (clear s) a).getD n 0).testBit i ↔
      (a.getD n 0).testBit i ∧ (i = 1 → n ∈ qs.map (·.decl.name) → (s.getD n 0).testBit 1) := by
  induction qs generalizing a with
  | nil => simp
  | cons q rest ih =>
    rw [List.foldl_cons,ih]
    simp only [List.map_cons,List.mem_cons,clear]
    split
    · rename_i drop
      rw [Std.HashMap.getD_insert]
      by_cases hit : q.decl.name = n
      · subst n
        have bit : (2 : Nat).testBit i = decide (i = 1) := by
          simpa only [Nat.pow_one,eq_comm] using (Nat.testBit_two_pow (n := 1) (m := i))
        simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_xor,bit]
        by_cases fp : i = 1 <;> simp_all
      · simp [hit,Ne.symm hit]
    · rename_i same
      by_cases hit : q.decl.name = n
      · subst n
        by_cases fp : i = 1 <;> simp_all
      · simp [Ne.symm hit]

theorem environment_iff (p : Checked) (n : String) (i : Nat) :
    ((environment p).getD n 0).testBit i ↔ Requires p n i := by
  unfold environment
  dsimp only
  split
  · rename_i plain
    have carried : ∀ q ∈ p.procs, Carries q i := by
      simp at plain
      exact fun q m => .inr (plain q m)
    exact (allPaths p n i).trans (unrestricted carried).symm
  change ((p.procs.foldl (clear (strict p)) (full p)).getD n 0).testBit i ↔ _
  rw [cleared,allPaths,strictPaths]
  by_cases fp : i = 1
  · subst i
    constructor
    · rintro ⟨h,required⟩
      apply required rfl
      cases h with
      | own seed =>
        obtain ⟨q,hit,_⟩ := seed
        exact List.mem_map.mpr ⟨q,List.mem_reverse.mp (List.mem_of_find?_eq_some hit),by simpa using List.find?_some hit⟩
      | call edge _ => obtain ⟨q,m,eq,_⟩ := edge; exact List.mem_map.mpr ⟨q,m,eq⟩
    · exact fun h => ⟨includes h,fun _ _ => h⟩
  · simp only [fp,false_implies,and_true]
    exact (unrestricted fun _ _ => .inl fp).symm

private theorem intersects (v m : Nat) :
    (v &&& m != 0) ↔ ∃ i, v.testBit i ∧ m.testBit i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro never
    have none : v &&& m = 0 := Nat.eq_of_testBit_eq fun i => by
      cases a : v.testBit i <;> cases b : m.testBit i <;> simp [a,b]
      exact never ⟨i,a,b⟩
    simp [none] at h
  · rintro ⟨i,a,b⟩
    apply bne_iff_ne.mpr
    intro h
    have eq := congrArg (·.testBit i) h
    simp [a,b] at eq

theorem mask_iff (p : Checked) (n : String) (m : Nat) :
    ((environment p).getD n 0 &&& m != 0) ↔ ∃ i, Requires p n i ∧ m.testBit i := by
  simp only [intersects,environment_iff]

@[simp] private theorem nine (i : Nat) : (9 : Nat).testBit i ↔ i = 3 ∨ i = 0 := by
  rw [show (9 : Nat) = 8 ||| 1 by decide,Nat.testBit_or]
  simp

@[simp] private theorem twelve (i : Nat) : (12 : Nat).testBit i ↔ i = 2 ∨ i = 3 := by
  rw [show (12 : Nat) = 4 ||| 8 by decide,Nat.testBit_or]
  simp

/-- A worker needs frame support if a transitive callee executes a
    frame operation or needs an incoming bank from an open boundary. -/
theorem runtime_iff (p : Checked) (n : String) (fresh : Bool) :
    ((environment p).getD n 0 &&& (if fresh then 8 else 9) != 0) ↔
      Requires p n 3 ∨ (fresh = false ∧ Requires p n 0) := by
  rw [mask_iff]
  cases fresh <;> simp [and_or_left,exists_or]

/-- Header inlining excludes both parallel and frame operations. -/
theorem stateless_iff (p : Checked) (n : String) :
    ((environment p).getD n 0 &&& 12 == 0) ↔ ¬Requires p n 2 ∧ ¬Requires p n 3 := by
  have hit := mask_iff p n 12
  simp only [twelve,and_or_left,exists_or,exists_eq_right,bne_iff_ne] at hit
  have miss := not_congr hit
  simpa using miss

end ViveProofs.Packages.Environment
