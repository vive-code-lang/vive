-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Host
import Vive.Core.Reference.Interleaving.History

namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy

def ordinary : Instr → Bool
  | .fault | .step (.bank ..) .. | .step (.protocol ..) .. |
    .step .choice .. | .step .joinStart .. => false
  | _ => true

def special (x : Instr) := x matches .step .joinStart .. | .step .choice .. | .step (.protocol _) .. | .step (.bank _) ..

def Routed (d : Proc) (positions : List Nat) (windows : List CallWindow) : Prop :=
  positions.length = d.args.length ∧ ∀ i : Fin d.args.length,
    (d.args[i].ty matches .buf _) → positions.count positions[i.val]! = 1 ∧ ∀ w ∈ windows, w.position ≠ i.val

instance (d xs ws) : Decidable (Routed d xs ws) := by unfold Routed; infer_instance

def Links (p : Checked) (names : List String) (caller : Proc) : Instr → Bool
  | .step (.call name _ xs ws) .. =>
    names.contains name && xs.all (· < caller.slots.length) &&
      (p.findProc? name).any (fun q => !q.decl.nativeLeaf.isSome || decide (Routed q.decl xs ws))
  | _ => true

def supported (p : Checked) (names : List String) (q : CheckedProc) (pc : Nat) (unwind : Bool := false) : Bool :=
  let ins := q.code[pc]!
  Schedule.bounds q.code.size ins && Links p names q.decl ins &&
    (ordinary ins || special ins || (unwind && (ins matches .fault)))

def Admitted (p : Checked) (names : List String) (q : CheckedProc) (unwind : Bool := false) : Prop :=
  (q.decl.nativeLeaf.isSome = true → Provider.direct q.decl = true ∧ q.decl.callback.isNone = true ∧
    (Foreign.checkShape q.decl p.records).isOk = true) ∧
  (q.decl.nativeLeaf.isSome = false → q.code.size > 0) ∧ ∀ i : Fin q.code.size, supported p names q i.val unwind

instance (p names q mode) : Decidable (Admitted p names q mode) := by unfold Admitted; infer_instance

def Control (p : Checked) (names : List String) (unwind : Bool := false) : Prop :=
  ∀ name ∈ names, (p.findProc? name).any (fun q => decide (Admitted p names q unwind)) = true

instance (p names mode) : Decidable (Control p names mode) := by unfold Control; infer_instance

def Registered (p : Checked) (names : List String) (q : CheckedProc) :=
  ∃ name ∈ names, p.findProc? name = some q

theorem Control.body (ok : Control p names mode) (seen : Registered p names q) : Admitted p names q mode := by
  obtain ⟨name,included,found⟩ := seen
  simpa only [found,Option.any_some,decide_eq_true_eq] using ok name included

theorem Admitted.classify {i : Nat} (body : Admitted p names q mode) (seen : q.code[i]? = some x) :
    Schedule.bounds q.code.size x = true ∧ Links p names q.decl x = true ∧
    ((ordinary x = true ∨ special x = true) ∨ (mode = true ∧ x = .fault)) := by
  have valid := body.2.2 ⟨i,(Array.getElem?_eq_some_iff.mp seen).1⟩
  simp only [supported,hit seen,Bool.and_eq_true,Bool.or_eq_true,and_assoc] at valid
  refine ⟨valid.1,valid.2.1,valid.2.2.imp_right ?_⟩
  rintro ⟨active,explicit⟩; cases x <;> first | contradiction | exact ⟨active,rfl⟩

theorem Admitted.instruction {i : Nat} (body : Admitted p names q) (seen : q.code[i]? = some x) :
    Schedule.bounds q.code.size x = true ∧ Links p names q.decl x = true ∧
    (ordinary x = true ∨ special x = true) := by
  simpa using body.classify seen

theorem Admitted.ordinary (body : Admitted p names q) (pc : Nat) : q.code[pc]? ≠ some .fault := by
  intro site
  rcases (body.instruction site).2.2 with plain|special <;> contradiction

theorem Admitted.calls {i : Nat} (body : Admitted p names q mode)
    (site : q.code[i]? = some (.step (.call child ts xs ws) y n)) (found : p.findProc? child = some f) :
    child ∈ names ∧ (∀ k ∈ xs, k < q.decl.slots.length) ∧ (f.decl.nativeLeaf.isSome = true → Routed f.decl xs ws) := by
  have ok := (body.classify site).2.1
  simp only [Links,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq,found,Option.any_some] at ok
  exact ⟨ok.1.1,ok.1.2,fun native => by simpa [native] using ok.2⟩

theorem found (read : Machine.findProc p name = .ok f) : p.findProc? name = some f := by
  rw [Checked.findProc?_eq]; exact procedure read

theorem stays (safe : Control p names mode) (registered : Registered p names q)
    (saved : Provider.SavedPath p policy supply q init current start ks) : Registered p names current := by
  induction saved with
  | root => exact registered
  | push _ _ site _ hit _ ih =>
    have resolved : p.findProc? _ = some _ := Checked.findProc?_eq _ _ ▸ hit
    exact ⟨_,((safe.body ih).calls site resolved).1,resolved⟩

theorem plain (entry : q.decl.nativeLeaf.isSome = false)
    (saved : Provider.SavedPath p policy supply q init current start ks) : current.decl.nativeLeaf.isSome = false := by
  cases saved <;> assumption

theorem currentPC (body : Admitted p names q mode) (entry : q.decl.nativeLeaf.isSome = false)
    (path : Provider.History p policy supply q start pc slots) : pc < q.code.size := by
  cases path with
  | entry => exact body.2.1 entry
  | jump _ seen => simpa [Schedule.bounds] using (body.classify seen).1
  | windowRefused _ seen _ | denied _ seen _ => exact of_decide_eq_true (Bool.and_eq_true_iff.mp (body.classify seen).1).2
  | op _ seen _ | scheduled _ seen _ | call _ seen _ _ _ _ | native _ seen _ _ _ _ =>
    have both := (body.classify seen).1
    simp only [Schedule.bounds,Bool.and_eq_true,decide_eq_true_eq] at both
    split <;> first | exact both.1 | exact both.2

end Vive.Core.Reference.Interleaving.Hosted
