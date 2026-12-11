-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Compiler.Optimization.OwnerDefaults.Foreign

/-! The modeled allocator takes the ordinary Reference decision and
    supplies arbitrary initial words. The worker clears the selected
    intervals only on success. The data may vary at every allocation. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference Machine
open Initialization (ZeroRanges)

def zeroRange (data : Array UInt64) (r : Interval) :=
  data.mapIdx (fun i w => if Includes r i then 0 else w)

def zeroRanges (data : Array UInt64) (rs : ZeroRanges) := rs.foldl zeroRange data

instance : Decidable (Covered rs i) := by
  unfold Covered
  infer_instance

@[simp] theorem zeroRanges_size (data : Array UInt64) (rs : ZeroRanges) :
    (zeroRanges data rs).size = data.size := by
  induction rs generalizing data with
  | nil => rfl
  | cons r rs ih =>
    change (zeroRanges (zeroRange data r) rs).size = data.size
    rw [ih]
    simp [zeroRange]

theorem zeroRanges_get (data : Array UInt64) (rs : ZeroRanges) (i : Nat) :
    (zeroRanges data rs)[i]? = data[i]?.map (fun w => if Covered rs i then 0 else w) := by
  induction rs generalizing data with
  | nil => simp [zeroRanges,Covered]
  | cons r rs ih =>
    change (zeroRanges (zeroRange data r) rs)[i]? = _
    rw [ih]
    have any : Covered (r :: rs) i ↔ Includes r i ∨ Covered rs i := by simp [Covered]
    by_cases here : Includes r i <;> by_cases more : Covered rs i <;>
      simp [zeroRange,any,here,more,Function.comp_def]

def fresh (initial : Array UInt64) (rs : ZeroRanges) : Patch :=
  ⟨Array.replicate initial.size 0,zeroRanges initial rs,by simp⟩

theorem fresh_safe (h : review g p initial.size ranges = .ok regions) : (fresh initial ranges).SafeAt g p := by
  intro i diff
  have bound : i < initial.size := by
    apply Classical.byContradiction
    intro no
    rw [getElem?_neg _ _ (by simpa [fresh] using no),getElem?_neg _ _ (by simpa [fresh] using no)] at diff
    contradiction
  have absent : ¬Covered ranges i := by
    intro yes
    simp only [fresh,zeroRanges_get,yes,↓reduceIte] at diff
    simp [bound] at diff
  simpa [fresh] using (reviewed h).2 i bound absent

abbrev Plan := String → Nat → Option ZeroRanges

def Valid (plan : Plan) (g : Checked) :=
  ∀ name pc proc dst words y n rs,
    g.findProc? name = some proc → proc.code[pc]? = some (.step (.alloc dst (.lit words)) y n) →
    plan name pc = some rs → ∃ regions, review g ⟨name,y,dst,[]⟩ words.toNat rs = .ok regions

def Resident (g : Checked) (proc : CheckedProc) := g.findProc? proc.decl.name = some proc

theorem resident (hit : g.findProc? name = some proc) : Resident g proc := by
  unfold Resident
  rw [Checked.findProc?_eq] at hit
  have eq := List.find?_some hit
  simp only [beq_iff_eq] at eq
  rw [eq,Checked.findProc?_eq]
  exact hit

def Linked (g : Checked) (f : Frame) (ks : List Continuation) :=
  Resident g f.proc ∧ ∀ k ∈ ks, Resident g k.caller.proc

def LinkedNext (g : Checked) : Next → Prop
  | .stop .. => True
  | .next f ks _ => Linked g f ks

theorem Linked.enter (found : g.findProc? name = some proc) : Linked g (frame proc args) [] :=
  ⟨resident found,by simp⟩

theorem Linked.advance (h : Linked g f ks) (ran : Machine.advance g policy f ks m = .ok out) : LinkedNext g out := by
  cases InstructionStep.observed ran with
  | jump _ | op _ _ | refused _ _ => exact h
  | ret _ =>
    cases ks with
    | nil => trivial
    | cons k ks => exact List.forall_mem_cons.mp h.2
  | call _ _ selected _ =>
    rw [← Checked.findProc?_eq] at selected
    exact ⟨resident selected,List.forall_mem_cons.mpr h⟩
  | fault _ => trivial

/-- One word for each offset the allocator might have initialized. -/
abbrev Contents := Nat → UInt64

def seed (n : Nat) (data : Contents) := (Array.replicate n (0 : UInt64)).mapIdx (fun i _ => data i)

@[simp] theorem seed_size : (seed n data).size = n := by simp [seed]

def allocate (data : Contents) (rs : ZeroRanges) (policy : RunPolicy) (f : Frame)
    (ks : List Continuation) (m : Memory) (i words y n : Nat) : Result Next := do
  let out ← newOwner policy f.slots m i words fun _ => pure (zeroRanges (seed words data) rs)
  return .next {f with pc := if out.ok then y else n,slots := out.slots} ks out.mem

def advance (plan : Plan) (data : Contents) (g : Checked) (policy : RunPolicy)
    (f : Frame) (ks : List Continuation) (m : Memory) : Result Next :=
  match f.proc.code[f.pc]?,plan f.proc.decl.name f.pc with
  | some (.step (.alloc i (.lit w)) y n),some rs => allocate data rs policy f ks m i w.toNat y n
  | _,_ => Machine.advance g policy f ks m

theorem allocation (h : Resident g f.proc) (site : f.proc.code[f.pc]? = some (.step (.alloc i (.lit words)) y n))
    (safe : review g ⟨f.proc.decl.name,y,i,[]⟩ words.toNat rs = .ok regions) :
    Together (Matching g) (Machine.advance g policy f ks m) (allocate data rs policy f ks m i words.toNat y n) := by
  let patch := fresh (seed words.toNat data) rs
  have licensed : patch.SafeAt g ⟨f.proc.decl.name,y,i,[]⟩ := fresh_safe (by simpa only [seed_size] using safe)
  have eq : patch.before = Array.replicate words.toNat 0 := by simp [patch,fresh]
  simp [Machine.advance,site,allocate,runOp,readArg,newOwner,bind,Except.bind,pure,Except.pure]
  cases req : Reference.request policy m words.toNat with
  | mk allowed mem =>
    cases allowed with
    | false => exact .ok (.next .same)
    | true =>
      refine .ok (.next (.here h .root ?_))
      change Changes g f.proc.decl.name y [] (f.slots.set! i (some (.owner mem.owners (Array.replicate words.toNat 0))))
        (f.slots.set! i (some (.owner mem.owners patch.after)))
      rw [← eq,← Patch.install]
      exact .patch licensed

theorem Valid.advance (planOK : Valid plan g) (h : Resident g f.proc) :
    Together (Matching g) (Machine.advance g policy f ks m) (OwnerDefaults.advance plan data g policy f ks m) := by
  unfold OwnerDefaults.advance
  split
  · rename_i site choice
    obtain ⟨_,safe⟩ := planOK _ _ _ _ _ _ _ _ h site choice
    exact allocation h site safe
  · exact Together.same Matching.same _

theorem Valid.step (ok : Valid plan g) (h : Linked g f ks) (rel : Aligned g f ks t ts) :
    Together (Matching g) (Machine.advance g policy f ks m) (OwnerDefaults.advance plan data g policy t ts m) :=
  rel.advance.chain (ok.advance (rel.location.1 ▸ h.1))

end Vive.Compiler.Optimization.OwnerDefaults
