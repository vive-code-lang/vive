-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Dependencies
import Vive.Compiler.Package.ABI
import Vive.Core.Check.Declared
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Requirements.Closure

/-! A native worker's calling convention includes its local requirements
    and those of transitive callees, including callbacks of foreign drivers. -/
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
  obtain ⟨_,listed,same⟩ := Requirements.mapM_member read driver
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
  have valid := Check.forM_ok rest member
  simp only [seen,↓reduceIte,Bool.or_eq_true] at valid
  split at valid
  · contradiction
  rename_i excluded
  simpa only [not_or,and_assoc,local_iff] using excluded

/-- Initial flags are read from the last declaration at the symbol. -/
def Requires (p : Checked) (n : String) (i : Nat) :=
  Inherits (Calls p) (fun s => ∃ q, p.procs.reverse.find? (·.decl.name == s) = some q ∧ Direct q i) n

private def row (q : CheckedProc) : Row Nat := ⟨q.decl.name,calls q,localFlags q⟩

theorem environment_iff (p : Checked) (n : String) (i : Nat) :
    ((environment p).getD n 0).testBit i ↔ Requires p n i := by
  have found := bits.analyze p.procs row i n
  simp only [Dependencies.bits_mem] at found
  apply found.trans
  apply Inherits.congr
  · intro src dst
    constructor
    · rintro ⟨r,hit,name,via⟩
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp hit
      exact ⟨q,m,name,(calls_iff q dst).mp via⟩
    · rintro ⟨q,hit,name,via⟩
      exact ⟨row q,List.mem_map.mpr ⟨q,hit,rfl⟩,name,(calls_iff q dst).mpr via⟩
  · intro s
    rw [bits.owns]
    simp only [Dependencies.stored,←List.map_reverse,List.find?_map,Function.comp_def,Dependencies.flags,
      Bool.not_false,Bool.or_true,Bool.and_true,row]
    cases p.procs.reverse.find? (·.decl.name == s) <;> simp [row,local_iff]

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
