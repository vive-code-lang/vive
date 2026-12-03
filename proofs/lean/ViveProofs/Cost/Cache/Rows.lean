-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Snapshot

/-! Row-level cache transparency. A cold admission and a restored
    admission expose the same observations when the saved value comes
    from the effective body check. Errors also agree. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Previous packageMemo)
open Diagnostics.Cache (key restored obtainProc)

def plain : Refine := fun q _ => .ok q

def selected (saved : Saved) (c : Bodies) (b : Body) := (restored c (packageMemo "" saved plain) b).isSome

def Recorded (c : Bodies) (b : Body) (old : Previous) :=
  ∃ fresh, c.admit b (c.plan b) = .ok fresh ∧ retained old = payload fresh

/-- Rows whose key test fails impose no condition on the saved data.
    Authenticity of a matching entry will follow from its producer. -/
def Genuine (c : Bodies) (saved : Saved) (read_ : Result Body) :=
  ∀ b, read_ = .ok b → selected saved c b → ∀ old, saved[b.decl.name]? = some old → Recorded c b old

def Respects (f : Refine) (observe : CheckedProc → CheckedProc) :=
  ∀ q quiet, (f (canonical q) quiet).map observe = (f q quiet).map observe

theorem plain_respects : Respects plain canonical := by
  intro q quiet
  simp [plain,Except.map]

/-- A refinement over packed data or a representation-independent API
    produces the same value from either state. -/
theorem canonical_refine (f : Refine) : Respects (fun q => f (canonical q)) id := by
  intro q quiet
  simp only [twice]

theorem cold (c b identity f) : restored c (packageMemo identity {} f) b = none := by
  unfold restored packageMemo
  simp

def refined (c : Bodies) (saved : Saved) (f : Refine) (b : Body) :=
  (obtainProc c (packageMemo "" saved f) b).bind fun q => f q c.withoutErr

private theorem fresh (c b f) :
    refined c {} f b = (c.admit b (c.plan b)).bind (fun q => f q c.withoutErr) := by
  unfold refined obtainProc; rw [cold]; rfl

theorem authentic (h : Genuine c saved (.ok b)) (hit : restored c (packageMemo identity saved f) b = some q) :
    ∃ fresh, c.admit b (c.plan b) = .ok fresh ∧ q = canonical fresh := by
  obtain ⟨old,idx,rebuild⟩ := restore_source (identity := identity) (f := f) hit
  have yes : selected saved c b := by
    change (restored c (packageMemo identity saved f) b).isSome
    rw [hit]
    rfl
  obtain ⟨new,checked,same⟩ := h b rfl yes old idx
  exact ⟨new,checked,by rw [rebuild,same,recreated (source checked)]⟩

theorem refinement (h : Genuine c saved (.ok b)) (stable : Respects f see) :
    (refined c saved f b).map see = (refined c {} f b).map see := by
  rw [fresh]
  unfold refined obtainProc
  cases hit : restored c (packageMemo "" saved f) b with
  | none => rfl
  | some old =>
    obtain ⟨q,valid,rfl⟩ := authentic h (identity := "") (f := f) hit
    rw [valid]
    exact stable q c.withoutErr

/-- Reuse is a performance observation. Normalization applies only
    to the result body and the bit recording whether it was reused. -/
def report (see : CheckedProc → CheckedProc) (r : Row) :=
  {r with member := {r.member with checked := see r.member.checked},reused := false}

private def row (c : Bodies) (d : Proc) (b : Body) (q : CheckedProc) (hit : Bool) : Row :=
  ⟨⟨d,q,c.withoutErr.contains d.name⟩,key c b,hit⟩

theorem issued (c : Bodies) (b : Body) :
    c.cached (packageMemo identity saved f) d (.ok b) =
      (refined c saved f b).map (fun q => row c d b q (selected saved c b)) := by
  change (do
    let q ← obtainProc c (packageMemo "" saved f) b
    let body ← f q c.withoutErr
    return row c d b body (selected saved c b)) = _
  unfold refined
  cases obtainProc c (packageMemo "" saved f) b with
  | error _ => rfl
  | ok p => simp only [bind,Except.bind]; cases f p c.withoutErr <;> rfl

private theorem examine (c : Bodies) (b : Body) :
    (c.cached (packageMemo identity saved f) d (.ok b)).map (report see) =
      ((refined c saved f b).map see).map (fun q => row c d b q false) := by
  rw [issued]; cases refined c saved f b <;> rfl

theorem transparent (h : Genuine c saved body) (stable : Respects f see) :
    (c.cached (packageMemo identity saved f) d body).map (report see) =
      (c.cached (packageMemo identity {} f) d body).map (report see) := by
  cases body with
  | error msg => rfl
  | ok b => rw [examine,examine,refinement h stable]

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

theorem batch (h : Authentic c locals saved) (stable : Respects f see) :
    (rows c locals (packageMemo identity saved f)).map (List.map (report see)) =
      (rows c locals (packageMemo identity {} f)).map (List.map (report see)) := by
  apply map_all
  rintro ⟨d,b⟩ m
  exact transparent (h _ m) stable

def observed (see : CheckedProc → CheckedProc) (x : List CheckedProc × List Row) :=
  (x.1.map see,x.2.map (report see))

def assemble (xs : List Row) := (xs.map (·.member.checked),xs)

private theorem check_eq (c : Bodies) (memo : Memo) :
    (c.check locals (some memo) excluded).map (observed see) =
      ((rows c locals memo).map (List.map (report see))).map assemble := by
  change ((rows c locals memo).bind (fun rs => .ok (assemble rs))).map _ = _
  cases rows c locals memo with
  | error _ => rfl
  | ok rs => simp [assemble,Except.bind,Except.map,observed,List.map_map,report,Function.comp_def]

theorem checked (h : Authentic c locals saved) (stable : Respects f see) :
    (c.check locals (some (packageMemo identity saved f)) excluded).map (observed see) =
      (c.check locals (some (packageMemo identity {} f)) excluded).map (observed see) := by
  rw [check_eq,check_eq,batch h stable]

end ViveProofs.Cost.Cache
