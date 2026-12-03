-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Package
import Vive.C.Scalar.Adapter
import ViveProofs.Renderer.Expressions

/-!
# C preflight expressions in a package host

A word contract tests an outer-to-inner sequence of constructor tags.
The final comparison detects a word outside its declared interval.
We interpret the expression as parsed in the wrapper's input scope.
-/
namespace ViveProofs.ABI.Packages.GuardC
open Vive.C.Scalar
open Vive.Compiler.Package (WordContract)
open Vive.Compiler.ValueABI (Words)
open Vive.Compiler.ValueABI.Contracts
open Renderer

def Incoming (get : Lookup) (w : Vive.Compiler.ValueABI.Words) (n : Nat) :=
  ∀ i < n, Eval get (.load (.temp i)) .u64 (w i).toNat

def compare (op : Binary) (i value : Nat) : Expr :=
  .binary op (.load (.temp i)) (.literal .u64 value)

def outside (r : WordContract) : Expr :=
  let lo := compare .lt r.slot r.low
  let hi := compare .gt r.slot r.high
  if r.low = 0 then hi else if r.high = 2^64-1 then lo
  else if r.wraps then .andAlso lo hi else .orElse lo hi

def tagTest (g : Nat × Nat) := compare .eq g.1 g.2

def tags (current : Expr) : Guards → Expr
  | [] => current
  | g::rest => tags (.andAlso current (tagTest g)) rest

/-- Left associativity here follows C's logical conjunction syntax. -/
def rejects (r : WordContract) : Expr :=
  match r.guards with
  | [] => outside r
  | g::gs => .andAlso (tags (tagTest g) gs) (outside r)

def selected (w : Vive.Compiler.ValueABI.Words) (gs : Guards) :=
  gs.all (fun g => w g.1 == g.2.toUInt64)

def invalid (w : Vive.Compiler.ValueABI.Words) (r : WordContract) :=
  selected w r.guards && !(r.contains (w r.slot).toNat (w r.slot).toNat)

theorem invalid_iff (r : WordContract) : invalid w r = false ↔ holds w r := by
  have h : selected w r.guards ↔ active w r.guards := by simp [selected,active]
  unfold invalid holds
  rw [← h]
  cases selected w r.guards <;> cases r.contains (w r.slot).toNat (w r.slot).toNat <;> decide

variable {n : Nat} {get : Lookup} {w : Vive.Compiler.ValueABI.Words}

private theorem fits (k : Nat) (ok : k < 2^64) : CType.u64.Fits k := by
  change 0 ≤ (k : Int) ∧ (k : Int) ≤ 2^64-1
  omega

private theorem eval_compare (input : Incoming get w n) (slot : i < n) (lim : k < 2^64) :
    (compare op i k).eval get = binary op ⟨.u64,(w i).toNat⟩ ⟨.u64,k⟩ :=
  eval_binary op (input i slot) (eval_literal (fits k lim))

private theorem eval_lt (input : Incoming get w n) (slot : i < n) (lim : k < 2^64) :
    Test get (compare .lt i k) ((w i).toNat < k) := by
  unfold Test
  rw [eval_compare input slot lim]
  change some (truth (CType.u64.convert (w i).toNat < CType.u64.convert k)) = _
  simp [convert_id (fits _ (w i).toNat_lt),convert_id (fits _ lim)]

private theorem eval_gt (input : Incoming get w n) (slot : i < n) (lim : k < 2^64) :
    Test get (compare .gt i k) (k < (w i).toNat) := by
  unfold Test
  rw [eval_compare input slot lim]
  change some (truth (CType.u64.convert k < CType.u64.convert (w i).toNat)) = _
  simp [convert_id (fits _ (w i).toNat_lt),convert_id (fits _ lim)]

private theorem eval_tag (input : Incoming get w n) (slot : g.1 < n) (lim : g.2 < 2^64) :
    Test get (tagTest g) (w g.1 == g.2.toUInt64) := by
  unfold Test tagTest
  rw [eval_compare input slot lim]
  change some (truth (CType.u64.convert (w g.1).toNat == CType.u64.convert g.2)) = _
  rw [convert_id (fits _ (w g.1).toNat_lt),convert_id (fits _ lim)]
  apply congrArg (fun b => some (truth b))
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Int.ofNat_inj,← UInt64.toNat_inj,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lim]

private theorem eval_or (hx : Test get x a) (hy : Test get y b) :
    Test get (.orElse x y) (a || b) := by
  unfold Test at *
  rw [Expr.eval, hx, hy]
  cases a <;> cases b <;> rfl

private theorem eval_outside (input : Incoming get w n) (h : wellFormed n r) :
    Test get (outside r) (!(r.contains (w r.slot).toNat (w r.slot).toNat)) := by
  obtain ⟨slot,_,low,high,special⟩ := h
  have hl := eval_lt input slot low
  have hh := eval_gt input slot high
  have size := (w r.slot).toNat_lt
  simp only [outside,WordContract.contains]
  split
  · rename_i eq
    have no : r.wraps = false := Bool.eq_false_iff.mpr (fun w => (special w).1 eq)
    simpa [no, eq, ← decide_not] using hh
  · split
    · rename_i eq
      have no : r.wraps = false := Bool.eq_false_iff.mpr (fun w => (special w).2 eq)
      simpa [no, show (w r.slot).toNat ≤ r.high by omega, ← decide_not] using hl
    · split
      · simpa [*,Bool.not_or,← decide_not,Bool.and_comm] using eval_and hl hh
      · simpa [*,Bool.not_and,← decide_not] using eval_or hl hh

private theorem eval_tags (input : Incoming get w n) (bg : guardBounds n gs) (h : Test get e start) :
    Test get (tags e gs) (start && selected w gs) := by
  induction gs generalizing e start with
  | nil => simpa [tags,selected] using h
  | cons g gs ih =>
    have ok := bg g (by simp)
    have next := eval_and h (eval_tag input ok.1 ok.2)
    have rest : guardBounds n gs := fun g m => bg g (List.mem_cons_of_mem _ m)
    simpa [tags,selected,Bool.and_assoc] using ih rest next

theorem eval_rejects (input : Incoming get w n) (h : wellFormed n r) :
    Test get (rejects r) (invalid w r) := by
  have body := eval_outside input h
  have bound := h.2.1
  unfold rejects invalid
  cases eq : r.guards with
  | nil => exact body
  | cons g gs =>
    rw [eq] at bound
    have ok := bound g (by simp)
    have rest : guardBounds n gs := fun x m => bound x (List.mem_cons_of_mem _ m)
    exact eval_and (eval_tags input rest (eval_tag input ok.1 ok.2)) body

theorem admitted_tests (input : Incoming get w n) (valid : within n rs) :
    admitted get (rs.map rejects) = some (rs.all fun r => !(invalid w r)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨good,tail⟩ := within_cons.mp valid
    simp only [List.map_cons,List.all_cons,admitted]
    rw [eval_rejects input good, ih tail]
    cases invalid w r <;> rfl

/-- The actual C expression sequence implements the package run-time
decision on every tuple admitted by the physical word signature. -/
theorem admission (schema : Vive.Compiler.ValueABI.PackageInput env name rs)
    (input : Incoming get w schema.shape.width) :
    admitted get (rs.map rejects) = some ((schema.shape.plan 0).run w) := by
  rw [admitted_tests input schema.sites]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  rw [schema.shape.plan_iff schema.parameters.valid, List.all_eq_true]
  simp only [Bool.not_eq_true',invalid_iff]
  change satisfy w rs ↔ _
  rcases schema with ⟨_,_,s,desc,rfl⟩
  rw [s.ranges_iff desc.valid]
  simp [active]

end ViveProofs.ABI.Packages.GuardC
