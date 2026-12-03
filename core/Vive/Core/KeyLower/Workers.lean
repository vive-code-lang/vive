-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Core.Result.Lists

/-! Pruning a concrete recheck selects existing bodies. It can restore
    private visibility or a public value-parameter interface. The
    physical instructions and the literal pool retain their indices. -/
namespace Vive.Core.KeyLower
open Result

inductive Rescoped (original : CheckedProc) : CheckedProc → Prop where
  | same : Rescoped original original
  | hide (prior : Rescoped original q) : Rescoped original {q with decl := {q.decl with isPrivate := true}}
  | expose (prior : Rescoped original q) (header : Proc) (values : header.valueInputs ≠ []) :
      Rescoped original {q with decl := ValueInputs.publicScope q.decl header}

theorem Rescoped.body (h : Rescoped a b) : b.decl.body = a.decl.body ∧ b.graph = a.graph := by
  induction h <;> first | exact ⟨rfl, rfl⟩ | assumption

theorem Rescoped.signature (h : Rescoped a b) :
    b.decl.params = a.decl.params ∧ b.decl.isMethod = a.decl.isMethod ∧ b.decl.nativeLeaf = a.decl.nativeLeaf := by
  induction h <;> first | exact ⟨rfl, rfl, rfl⟩ | assumption

/-- Forget just the visibility bit. Frame checking uses the procedure's
    local names and layout independently of its export status. -/
def unhide (q : CheckedProc) := {q with decl := {q.decl with isPrivate := false}}

theorem Rescoped.unhide (h : Rescoped a b) (plain : b.decl.valueInputs = []) : unhide b = unhide a := by
  induction h with
  | same => rfl
  | hide _ ih => exact ih plain
  | expose _ _ values _ => exact (values plain).elim

private def Workers (p : Checked) (qs : List CheckedProc) :=
  ∀ q ∈ qs, ∃ a ∈ p.procs, Rescoped a q

def Pruned (p q : Checked) : Prop := q.records = p.records ∧ q.byteData = p.byteData ∧ q.methods = p.methods ∧ Workers p q.procs

theorem Pruned.worker (h : Pruned p q) (member : b ∈ q.procs) : ∃ a ∈ p.procs, Rescoped a b := h.2.2.2 b member

theorem procedure_member {p : Checked} (found : p.procedure name = .ok q) : q ∈ p.procs := by
  unfold Checked.procedure at found
  rw [Checked.findProc?_eq] at found
  cases atName : p.procs.find? (·.decl.name == name) <;> simp only [atName, Option.elim] at found <;> cases found
  exact List.mem_of_find?_eq_some atName

private theorem lookup_mem {xs : List (String × Proc)} (h : xs.lookup n = some d) : (n,d) ∈ xs := by
  obtain ⟨before,after,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem ConcreteImage.prune_workers (image : ConcreteImage)
    (done : image.prune source checked entry roots = .ok graph) : Pruned checked graph := by
  obtain ⟨used, _, done⟩ := bind_ok done
  obtain ⟨procs, mapped, done⟩ := bind_ok done
  have original : Workers checked procs := by
    intro q hit
    obtain ⟨_, _, made⟩ := mapM_produced mapped hit
    exact ⟨q, procedure_member made, .same⟩
  let hidden := if image.privateNames.isEmpty then procs else procs.map fun proc =>
    if image.privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
  have kept : Workers checked hidden := by
    unfold hidden
    split
    · exact original
    intro q hit
    obtain ⟨x, old, rfl⟩ := List.mem_map.mp hit
    obtain ⟨a, member, prior⟩ := original x old
    refine ⟨a, member, ?_⟩
    split <;> first | exact prior | exact prior.hide
  cases flag : (source.procs.filter fun proc => !proc.decl.valueInputs.isEmpty).isEmpty <;>
    simp only [flag, Bool.false_eq_true, ↓reduceIte, pure_bind] at done <;> cases done
  · refine ⟨rfl, rfl, rfl, fun b hit => ?_⟩
    obtain ⟨x, old, rfl⟩ := List.mem_map.mp hit
    obtain ⟨a, member, prior⟩ := kept x old
    refine ⟨a, member, ?_⟩
    split <;> try exact prior
    rename_i header lookup
    apply prior.expose header
    obtain ⟨_, _, pair⟩ := List.mem_filterMap.mp (lookup_mem lookup)
    obtain ⟨q, hit, eq⟩ := Option.map_eq_some.mp pair
    have header_ := congrArg Prod.snd eq
    change q.decl = header at header_
    rw [← header_]
    simpa using (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).2
  · exact ⟨rfl, rfl, rfl, kept⟩

theorem lowerInstances_build (done : lowerInstances p entry all keep roots = .ok result) :
    (keep = true ∧ result.1 = p) ∨
      ∃ wanted image checked, ConcreteImage.build p entry all wanted = .ok image ∧
        image.recheck = .ok checked ∧ Pruned checked result.1 := by
  unfold lowerInstances at done
  obtain ⟨requests, _, done⟩ := bind_ok done
  by_cases reuse : (keep && p.methods.isEmpty && requests.isEmpty && all.all (·.types.isEmpty)) = true
  all_goals simp only [reuse, ↓reduceIte, pure_bind] at done
  · cases done
    simp only [Bool.and_eq_true] at reuse
    exact .inl ⟨reuse.1.1.1, rfl⟩
  obtain ⟨image, built, done⟩ := bind_ok done
  obtain ⟨checked, accepted, done⟩ := bind_ok done
  refine .inr ⟨_, _, _, built, accepted, ?_⟩
  cases edits : p.residentEdits.isEmpty <;> simp only [edits, Bool.false_eq_true, ↓reduceIte] at done
  all_goals
    repeat' first
      | solve
        | obtain ⟨f, h, done⟩ := bind_ok done
          have retained := image.prune_workers h
          cases done
          exact retained
      | obtain ⟨_, _, done⟩ := bind_ok done
      | contradiction
      | split at done

theorem lowerKeys_build (done : lowerKeys p name = .ok graph) :
    ∃ all wanted image checked, ConcreteImage.build p name all wanted = .ok image ∧
      image.recheck = .ok checked ∧ Pruned checked graph := by
  obtain ⟨all, _, done⟩ := bind_ok done
  obtain ⟨_, made, eq⟩ := bind_ok done
  cases eq
  rcases lowerInstances_build made with ⟨impossible, _⟩ | h
  · contradiction
  · exact ⟨all, h⟩

end Vive.Core.KeyLower
