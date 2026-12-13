-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Snapshot

/-! Row-level cache transparency. A cold admission and a restored
    admission expose the same observations when the saved value comes
    from the effective body check. Errors also agree. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Previous packageMemo)
open Diagnostics.Cache (key restored obtainProc)

def selected (saved : Saved) (c : Bodies) (b : Body) := (restored c (packageMemo "" saved) b).isSome

def Recorded (c : Bodies) (b : Body) (old : Previous) :=
  ∃ fresh, c.admit b (c.plan b) = .ok fresh ∧ retained old = payload fresh

/-- Rows whose key test fails impose no condition on the saved data.
    Authenticity of a matching entry will follow from its producer. -/
def Genuine (c : Bodies) (saved : Saved) (read_ : Result Body) :=
  ∀ b, read_ = .ok b → selected saved c b → ∀ old, saved.frames[b.decl.name]? = some old → Recorded c b old

theorem cold (c b identity) : restored c (packageMemo identity {}) b = none := by
  unfold restored packageMemo
  simp

theorem memo_nil (name source records) :
    packageMemo name (savedRows [] source records) = packageMemo name {} := by
  simp [packageMemo,savedRows,Vive.Compiler.Package.MemoSnapshot.openRows,Std.HashMap.ofList_nil]

theorem authentic (h : Genuine c saved (.ok b)) (hit : restored c (packageMemo identity saved) b = some q) :
    c.admit b (c.plan b) = .ok q := by
  obtain ⟨old,idx,rebuild⟩ := restore_source (identity := identity) hit
  have yes : selected saved c b := by
    change (restored c (packageMemo identity saved) b).isSome
    rw [hit]
    rfl
  obtain ⟨new,checked,same⟩ := h b rfl yes old idx
  rw [rebuild,same,recreated (source checked)]
  exact checked

theorem obtained (h : Genuine c saved (.ok b)) :
    obtainProc c (packageMemo identity saved) b = c.admit b (c.plan b) := by
  unfold obtainProc
  cases hit : restored c (packageMemo identity saved) b with
  | none => rfl
  | some old => exact (authentic h (identity := identity) hit).symm

/-- Erase the bit recording whether a check was reused. -/
def report (r : Row) := {r with reused := false}

private def row (c : Bodies) (d : Proc) (b : Body) (q : CheckedProc) (hit : Bool) : Row :=
  ⟨⟨d,q,c.withoutErr.contains d.name⟩,key c b,hit⟩

theorem issued (c : Bodies) (b : Body) :
    c.cached (packageMemo identity saved) d (.ok b) =
      (obtainProc c (packageMemo identity saved) b).map (fun q => row c d b q (selected saved c b)) := by
  change (do
    let q ← obtainProc c (packageMemo identity saved) b
    return row c d b q (selected saved c b)) = _
  cases obtainProc c (packageMemo identity saved) b <;> rfl

/-- Reuse restores frame data. The declaration and graph come from the current source. -/
theorem row_source {c : Bodies} (got : c.cached (packageMemo label saved) sig (.ok b) = .ok r) :
    r.inputs = key c b ∧ Source c b r.member.checked := by
  rw [issued] at got
  cases h : obtainProc c (packageMemo label saved) b <;> rw [h] at got
  · contradiction
  cases Except.ok.inj got
  refine ⟨rfl,?_⟩
  unfold obtainProc at h
  cases old : restored c (packageMemo label saved) b <;> rw [old] at h
  · exact source h
  cases h
  obtain ⟨_,_,rfl⟩ := restore_source old
  exact ⟨rfl,rfl,rfl⟩

private theorem examine (c : Bodies) (b : Body) :
    (c.cached (packageMemo identity saved) d (.ok b)).map report =
      (obtainProc c (packageMemo identity saved) b).map (fun q => row c d b q false) := by
  rw [issued]; cases obtainProc c (packageMemo identity saved) b <;> rfl

theorem transparent (h : Genuine c saved body) :
    (c.cached (packageMemo identity saved) d body).map report =
      (c.cached (packageMemo identity {}) d body).map report := by
  cases body with
  | error msg => simp only [Bodies.cached,bind,Except.bind]
  | ok b =>
    rw [examine,examine,obtained h]
    simp [obtainProc,cold]

def rows (c : Bodies) (locals : List Proc) (memo : Memo) :=
  (locals.zip c.resolved).mapM (fun (d,b) => c.cached memo d b)

def Authentic (c : Bodies) (locals : List Proc) (saved : Saved) :=
  ∀ x ∈ locals.zip c.resolved, Genuine c saved x.2

private theorem mapped {x : α} {xs : List α} {get : α → Result β} {see : β → γ} :
    ((x::xs).mapM get).map (List.map see) = (do
      let v ← (get x).map see
      let vs ← (xs.mapM get).map (List.map see)
      return v::vs) := by
  rw [List.mapM_cons]
  cases get x <;> cases xs.mapM get <;> rfl

private theorem map_all {get fresh : α → Result β} {xs : List α} {see : β → γ}
    (same : ∀ x ∈ xs, (get x).map see = (fresh x).map see) :
    (xs.mapM get).map (List.map see) = (xs.mapM fresh).map (List.map see) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    rw [mapped,mapped,head,ih tail]

theorem batch (h : Authentic c locals saved) :
    (rows c locals (packageMemo identity saved)).map (List.map report) =
      (rows c locals (packageMemo identity {})).map (List.map report) := by
  apply map_all
  rintro ⟨d,b⟩ m
  exact transparent (h _ m)

def observed (x : List CheckedProc × List Row) :=
  (x.1,x.2.map report)

def assemble (xs : List Row) := (xs.map (·.member.checked),xs)

private theorem check_eq (c : Bodies) (memo : Memo) :
    (c.check locals (some memo) excluded).map observed =
      ((rows c locals memo).map (List.map report)).map assemble := by
  change ((rows c locals memo).bind (fun rs => .ok (assemble rs))).map _ = _
  cases rows c locals memo with
  | error _ => rfl
  | ok rs => simp [assemble,Except.bind,Except.map,observed,List.map_map,report,Function.comp_def]

theorem checked (h : Authentic c locals saved) :
    (c.check locals (some (packageMemo identity saved)) excluded).map observed =
      (c.check locals (some (packageMemo identity {})) excluded).map observed := by
  rw [check_eq,check_eq,batch h]

end ViveProofs.Cost.Cache
