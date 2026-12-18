-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.MethodNames
import Vive.Core.KeyLower.Concrete
import Vive.Core.Result.Lists

/-! A concrete image reifies each dispatch to its selected worker.
    It carries no lexical method bindings through the recheck, so
    the remaining method table cannot invoke a default target. -/
namespace Vive.Core
open Result

def MethodTable.NoDefaults (table : MethodTable) := ∀ b ∈ table, b.2.hasDefault = false

theorem MethodTable.NoDefaults.lookup (h : MethodTable.NoDefaults table) (hit : table.lookup name = some b) :
    b.hasDefault = false := by
  obtain ⟨before,after,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  exact h (name,b) (by simp)

theorem Check.parallel_bindings (hit : parallelProviders p headers = .ok q) : q.bindings = p.bindings := by
  unfold parallelProviders at hit
  simp only [pure_bind] at hit
  repeat' first | cases hit; rfl | obtain ⟨_,_,hit⟩ := bind_ok hit | split at hit | contradiction

theorem ExclusiveSlices.lower_bindings (hit : lower p headers inputs pkg retain templates = .ok (raw,workers,authored,residents)) :
    raw.bindings = p.bindings := by
  unfold lower at hit
  simp only [pure_bind] at hit
  repeat' first | cases hit; rfl | obtain ⟨_,_,hit⟩ := bind_ok hit | split at hit | contradiction

theorem Admission.lowerSlices_bindings (hit : lowerSlices mode p headers imports memo = .ok (raw,workers,authored,residents)) :
    raw.bindings = p.bindings := by
  cases mode
  · exact ExclusiveSlices.lower_bindings hit
  cases Except.ok.inj hit
  rfl

def MethodTable.Unbound (table : MethodTable) := ∀ pair ∈ table, pair.2 = {hasDefault := false}

theorem MethodTable.Unbound.noDefaults {table : MethodTable} (h : table.Unbound) : table.NoDefaults := by
  intro pair mem
  rw [h pair mem]

theorem MethodTable.Unbound.absent {table : MethodTable} (h : table.Unbound) (ok : table.select req = .ok chosen) : table.lookup req.name = none := by
  cases found : table.lookup req.name
  · rfl
  rename_i row
  obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp found
  have empty : row = {hasDefault := false} := h (req.name,row) (by rw [eq]; simp)
  have recv : row.receiverTarget? req.types = none := by
    cases eq : req.types <;> simp [ProcedureBindings.receiverTarget?,empty,eq]
  have family : row.familyTarget? req.types = none := by
    simp only [ProcedureBindings.familyTarget?,empty,Bool.false_eq_true,↓reduceIte]
    split <;> rfl
  simp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct,MethodTable.step,ProcedureBindings.choose,found,recv,family] at ok
  simp [empty,throw] at ok

theorem Methods.link_unbound (hit : link p scope [] = .ok table) (h : p.bindings = []) : table.Unbound := by
  unfold link at hit
  simp only [h,List.forIn_nil,List.nil_append,pure_bind] at hit
  split at hit
  all_goals
    try obtain ⟨_,_,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    intro b mem
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp mem
    split at eq <;> first | contradiction | cases eq; rfl

theorem ExclusiveSlices.Authored.unbound (h : MethodTable.Unbound src)
    (hit : linkMethods authored targets_ src = .ok table) : table.Unbound := by
  intro b mem
  obtain ⟨⟨n,d⟩,old,done⟩ := mapM_produced hit mem
  have row : d = {hasDefault := false} := h (n,d) old
  subst d
  simp only [List.mapM_nil,pure_bind] at done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases done
  rfl

theorem Admission.bound_unbound (empty : p.bindings = []) (done : bindBodies p mode {} memo = .ok bound) :
    bound.methods.Unbound := by
  unfold bindBodies at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,providers,done⟩ := bind_ok done
  obtain ⟨⟨raw,workers,authored,residents⟩,lowered,done⟩ := bind_ok done
  have providers_ := Check.parallel_bindings providers
  have from_ := lowerSlices_bindings lowered
  have bindings : raw.bindings = [] := from_.trans (providers_.trans empty)
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨initial,linked,done⟩ := bind_ok done
  have methods := Methods.link_unbound linked bindings
  cases authored
  · simp only [pure_bind] at done
    cases done
    exact methods
  obtain ⟨_,converted,done⟩ := bind_ok done
  cases done
  exact ExclusiveSlices.Authored.unbound methods converted

theorem Admission.prepared_unbound (empty : p.bindings = []) (done : prepareBindings p mode {} memo = .ok unit) :
    unit.checked.methods.Unbound := by
  obtain ⟨bound,read,done⟩ := bind_ok done
  have table := bound_unbound empty read
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases done
  simpa only [Methods.inherit_methods,ByteLiterals.intern_methods] using table

theorem KeyLower.ConcreteImage.no_bindings (built : ConcreteImage.build p entry all requests = .ok image) :
    image.program.bindings = [] := by
  obtain ⟨_,_,built⟩ := bind_ok built
  obtain ⟨_,_,built⟩ := bind_ok built
  cases built
  rfl

theorem KeyLower.ConcreteImage.recheck_unbound (built : ConcreteImage.build p entry all requests = .ok image)
    (hit : image.recheck = .ok out) : out.methods.Unbound := by
  obtain ⟨_,done,rfl⟩ := image.recheck_prepared hit
  exact Admission.prepared_unbound (no_bindings built) done

theorem KeyLower.ConcreteImage.recheck_noDefaults (built : ConcreteImage.build p entry all requests = .ok image)
    (hit : image.recheck = .ok out) : out.methods.NoDefaults :=
  (image.recheck_unbound built hit).noDefaults

end Vive.Core

