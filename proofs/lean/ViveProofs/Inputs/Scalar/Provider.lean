-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Inspection

/-! The recursive scalar checker can establish a closed justification
    without a separate arity premise for the graph. An opaque provider
    advertises positions within its declared ABI. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core

def Bounded (g : Checked) :=
  ∀ n q w, g.findProc? n = some q → provider? q.decl = some w → ∀ i ∈ w.readOnly, i < q.decl.args.length

def Opaque (g : Checked) :=
  ∀ n q w, g.findProc? n = some q → provider? q.decl = some w → q.code.toList = []

theorem provider_iff (d : Proc) : provider? d = some w ↔ d.nativeLeaf = some (.linked w) := by
  unfold provider?
  cases d.nativeLeaf
  · simp
  rename_i l
  cases l <;> simp

variable {g : Checked} {mode grants : Bool}

theorem Body.bound (ok : Body q i a) : i < q.decl.args.length := by
  have row := ok.1
  by_cases no : i < q.decl.args.length
  · exact no
  have eq : q.decl.args[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt no)
  unfold ScalarInputs.eligible at row
  split at row
  · simp [Foreign.retainedInput,eq] at row
  · split at row <;> simp [eq] at row

theorem Observed.position (h : Observed g grants a j) (valid : grants → Bounded g) : Position g j := by
  obtain ⟨q,m,s⟩ := h
  refine ⟨q,m,?_⟩
  unfold Check at s
  split at s
  · exact s.bound
  rename_i w source
  split at s
  · rename_i use_
    exact valid use_ _ _ _ m source _ s
  · exact s.bound

theorem Authorized.formed (h : Authorized g grants r) (valid : grants → Bounded g) : WellFormed g r :=
  fun j step => (h j step).position valid

theorem Observed.assigned (m : Observed g mode a (n,i)) (s : mode → Opaque g)
    (read : g.findProc? n = some q) (step : Sends q i j) : a j := by
  obtain ⟨_,e,t⟩ := m
  cases Option.some.inj (e.symm.trans read)
  unfold Check at t
  split at t
  · exact t.assigned step
  rename_i w source
  split at t
  · rename_i use_
    obtain ⟨_,_,_,_,_,call_,_⟩ := step
    rw [s use_ _ _ _ read source] at call_
    cases call_
  · exact t.assigned step

theorem reached (checked_ : checked g mode r) (native : mode → Opaque g)
    (path : Flow g r j) : j ∈ ScalarInputs.forwardingPlan g r := by
  obtain ⟨start,ok⟩ := checked_iff.mp checked_
  induction path with
  | root => exact start
  | pass _ proc step ih => exact (ok _ ih).assigned native proc step

theorem issued (simple : g.methods = []) (native : mode → Opaque g) (c : checked g mode r) :
    Authorized g mode r := by
  have each := (checked_iff.mp c).2
  exact fun j h => (each _ (reached c native ((Traversal.flow simple).mp h))).replace (fun _ _ => trivial)

theorem assured (bodies : mode → Bounded g) (c : Authorized g mode r) : checked g mode r :=
  (checked_of_valid (c.formed bodies)).mpr c

theorem verified (simple : g.methods = []) (native : mode → Opaque g) (bounds : mode → Bounded g) :
    checked g mode r ↔ Authorized g mode r := ⟨issued simple native,assured bounds⟩

theorem full (simple : g.methods = []) : checked g false r ↔ Authorized g false r := verified simple (by simp) (by simp)

end ViveProofs.Inputs.Scalar
