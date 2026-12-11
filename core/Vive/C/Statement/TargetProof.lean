-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render

namespace Vive.C.Statement

private def Condition.holds (features : String → Bool) : Condition → Bool
  | .always => true
  | .flag test enabled => features test == enabled
  | .both l r => Condition.holds features l && Condition.holds features r
  | .either l r => Condition.holds features l || Condition.holds features r

private theorem holds_under (features : String → Bool) (c : Condition) (s : String) (b : Bool) :
    (c.under s b).holds features = (c.holds features && (features s == b)) := by
  cases c <;> simp [Condition.under,Condition.holds]

private theorem holds_union (features : String → Bool) (x y : Condition) :
    (x.union y).holds features = (x.holds features || y.holds features) := by
  unfold Condition.union
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with hu | ho
    · rcases Bool.or_eq_true_iff.mp hu with hx | hy
      · obtain rfl := beq_iff_eq.mp hx; simp [Condition.holds]
      · obtain rfl := beq_iff_eq.mp hy; simp [Condition.holds]
    · cases x with
      | flag s a =>
        cases y with
        | flag t b =>
          obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp ho
          obtain rfl := beq_iff_eq.mp ht
          change true = ((features s == a) || (features s == b))
          cases a <;> cases b <;> cases features s <;> simp_all
        | always | both | either => simp [Condition.opposite] at ho
      | always | both | either => cases y <;> simp [Condition.opposite] at ho
  split
  · rename_i h; obtain rfl := beq_iff_eq.mp h; simp
  rfl

/-- Whether a selected target configuration contains a syntactic jump. -/
def hasJump (features : String → Bool) (name : String) : Statement → Bool
  | .text _ | .mark _ => false
  | .jump dest => name == dest
  | .located _ body => hasJump features name body
  | .append l r => hasJump features name l || hasJump features name r
  | .whenTarget test y => features test && hasJump features name y
  | .target test y n => if features test then hasJump features name y else hasJump features name n

private def enabled (features : String → Bool) (m : Targets) (name : String) : Bool :=
  (m[name]?).any (Condition.holds features)

private theorem collect_correct (features : String → Bool) (name : String) (s : Statement)
    (scope : Condition) (m : Targets) :
    enabled features (collectTargets scope m s) name =
      (enabled features m name || (scope.holds features && hasJump features name s)) := by
  induction s generalizing scope m with
  | text | mark => simp [hasJump,collectTargets]
  | jump dest =>
    by_cases eq : name = dest
    · subst dest
      cases prior : m[name]? <;> simp [collectTargets,enabled,prior,hasJump,holds_union,Bool.or_comm]
    · simp [collectTargets,enabled,Std.HashMap.getElem?_alter,hasJump,eq,Ne.symm eq]
  | located loc body ih => simpa only [collectTargets,hasJump] using ih scope m
  | append l r il ir =>
    simp only [collectTargets,ir,il,hasJump]
    cases enabled features m name <;> cases scope.holds features <;> simp
  | whenTarget test y iy =>
    simp only [collectTargets,iy,holds_under,hasJump]
    cases features test <;> simp
  | target test y n iy ih =>
    simp only [collectTargets,ih,iy,holds_under,hasJump]
    cases features test <;> simp

private theorem fold_correct (features : String → Bool) (name : String) (lines : List Statement) (m : Targets) :
    enabled features (lines.foldl (collectTargets .always) m) name =
      (enabled features m name || lines.any (hasJump features name)) := by
  induction lines generalizing m with
  | nil => simp
  | cons s tail ih => simp [ih,collect_correct,Condition.holds,Bool.or_assoc]

/-- Interpret the renderer's condition for a label in a selected target build. -/
def labelEnabled (features : String → Bool) (name : String) (lines : List Statement) : Bool :=
  enabled features (targets lines) name

/-- In every assignment of target flags the function-wide label condition
    is true precisely when its selected statement bodies contain a jump to it. -/
theorem targets_exact (features : String → Bool) (name : String) (lines : List Statement) :
    labelEnabled features name lines = lines.any (hasJump features name) := by
  unfold labelEnabled targets
  rw [fold_correct]
  simp [enabled]

end Vive.C.Statement
