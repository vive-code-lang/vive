-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeInputs

/-! Every private binding has a public formal. Fresh expansion also creates a local of the same type, which witnesses retention through exclusive slice lowering. -/
namespace Vive.Core.Check.Working
open Result ValueInputs

def Twin (args locals : List Slot) (name : String) :=
  ∃ s ∈ args, s.name = name ∧ ∃ t ∈ locals, s.ty = t.ty

def Twins (d : Proc) := ∀ n ∈ d.valueInputs ++ d.stagedResults, Twin d.args d.locals n

def Registered (d : Proc) := d.valueInputs ++ d.stagedResults ⊆ d.args.map (·.name)

instance : Decidable (Registered d) := by unfold Registered; infer_instance

theorem Twin.name (h : Twin args locals n) : n ∈ args.map (·.name) := by
  obtain ⟨s,mem,eq,_⟩ := h
  exact List.mem_map.mpr ⟨s,mem,eq⟩

theorem Twins.registered (h : Twins d) : Registered d := fun _ m => (h _ m).name

private theorem Twin.extend (h : Twin args xs n) (sub : xs ⊆ ys) : Twin args ys n := by
  obtain ⟨s,mem,eq,t,base,ty⟩ := h
  exact ⟨s,mem,eq,t,sub base,ty⟩

private def Staged (d : Proc) := ∀ n ∈ d.stagedResults, Twin d.args d.locals n

private theorem staged (done : StagedResults.expand d = .ok q) :
    q = d ∨ q.args = d.args ∧ q.valueInputs = d.valueInputs ∧ Staged q := by
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; try exact .inl rfl
  refine .inr ⟨rfl,rfl,?_⟩
  intro n hit
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hit
  exact ⟨s,(List.mem_filter.mp mem).1,rfl,_,List.mem_append_right _ (List.mem_map_of_mem mem),rfl⟩

private theorem copies (done : copyInputs d names = .ok q) :
    (q.args = d.args ∧ q.valueInputs = d.valueInputs ∧ q.stagedResults = d.stagedResults) ∧
    ∀ n, Twin d.args d.locals n ∨ n ∈ names → Twin q.args q.locals n := by
  obtain ⟨⟨cs,init⟩,loop,done⟩ := bind_ok done
  cases done
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  intro n from_
  refine forIn_keeps (d:=n) loop (fun x => Twin d.args (d.locals ++ x.1.toList) n) (by simpa using from_) ?_
  rintro key ⟨xs,ys⟩ next add
  split at add <;> try contradiction
  rename_i arg found
  split at add <;> try contradiction
  cases add
  refine ⟨_,rfl,?_⟩
  simp only [Array.push_toList,←List.append_assoc]
  rintro (known|rfl)
  · exact known.extend (fun _ x => List.mem_append_left _ x)
  have name := List.find?_some found
  exact ⟨arg,List.mem_of_find?_eq_some found,eq_of_beq name,
    _,List.mem_append_right _ List.mem_cons_self,rfl⟩

private theorem fresh (initial : d.stagedResults = []) (run : ValueInputs.expand d = .ok q) : Twins q := by
  obtain ⟨s,first,last⟩ := bind_ok run
  have ready : Staged s := by
    rcases staged first with rfl|⟨_,_,h⟩
    · simp [Staged,initial]
    exact h
  simp only [pure_bind] at last
  split at last
  · rename_i empty
    cases last
    simpa [Twins,List.isEmpty_iff.mp empty,Staged] using ready
  split at last <;> try contradiction
  split at last <;> try contradiction
  obtain ⟨⟨_,values,results⟩,added⟩ := copies last
  intro n mem
  rw [values,results] at mem
  exact added _ ((List.mem_append.mp mem).symm.imp_left (ready _))

private theorem stage_registered (done : StagedResults.expand d = .ok q) (ok : Registered d) : Registered q := by
  rcases staged done with rfl|⟨args,values,typed⟩
  · exact ok
  intro n hit
  rcases List.mem_append.mp hit with hit|hit
  · rw [values] at hit
    rw [args]
    exact ok (List.mem_append_left _ hit)
  exact (typed _ hit).name

private theorem checked (done : ValueInputs.recheck d = .ok q) (ok : Registered d) : Registered q := by
  unfold ValueInputs.recheck at done
  split at done
  · exact stage_registered done ok
  obtain ⟨s,first,last⟩ := bind_ok done
  have initial := stage_registered first ok
  simp only [pure_bind] at last
  split at last
  · cases last; exact initial
  split at last <;> try contradiction
  split at last <;> try contradiction
  obtain ⟨⟨args,values,results⟩,_⟩ := copies last
  simpa only [Registered,args,values,results] using initial

theorem generated (done : addGenerated d names = .ok q) (ok : Registered d) : Registered q := by
  obtain ⟨⟨args,values,results⟩,more⟩ := copies done
  intro n mem
  rw [values,results] at mem
  rcases List.mem_append.mp mem with old|old
  · rcases List.mem_append.mp old with hit|new
    · rw [args]; exact ok (List.mem_append_left _ hit)
    exact (more _ (.inr new)).name
  rw [args]; exact ok (List.mem_append_right _ old)

/-- Byte maps on a float family are rejected during publication. -/
def Initial (recheck : Bool) (d : Proc) :=
  (if recheck then Registered d else Twins d) ∨ (d.floatFamily ∧ d.byteMap.isSome)

theorem Initial.promote (h : Initial false d) : Initial true d := h.imp_left Twins.registered

theorem Initial.plain (values : d.valueInputs = []) (staged : d.stagedResults = []) : Initial mode d := by
  cases mode <;> simp [Initial,Twins,Registered,values,staged]

theorem expand {recheck : Bool} (done : Admission.expandInput recheck d = .ok r) (ok : recheck → Registered d) : Initial recheck r := by
  let q := if recheck then d else {d with
    childWindows := [], stagedResults := []
    args := d.args.map fun s => {s with placeHome := none}
    locals := d.locals.map fun s => {s with placeHome := none}}
  change (match q.byteMap with
    | some spec => if q.floatFamily then pure q else pure { (spec.elaborate q.name q.origin q.location q.isPrivate) with sourceName := q.sourceName }
    | none => atSource q.location (if recheck then ValueInputs.recheck q else ValueInputs.expand q)) = Except.ok r at done
  split at done
  · rename_i spec map_
    split at done
    · rename_i family
      rw [←Except.ok.inj done]
      exact .inr ⟨family,by simp [map_]⟩
    rw [←Except.ok.inj done]
    exact Initial.plain rfl rfl
  have read := of_mapError done
  cases recheck
  · exact .inl (fresh rfl read)
  exact .inl (checked read (ok rfl))

abbrev All (mode : Bool) (ds : List Proc) := ∀ d ∈ ds, Initial mode d

theorem parallel (input : All mode p.procs) (done : parallelProviders p [] = .ok q) : All mode q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact input d mem
  | forward _ _ _ _ _ _ _ _ empty => exact Initial.plain empty.1 empty.2

theorem installed (input : All true ds) (h : ProcedureScope.bind ds stable = .ok scope) : All true scope.procs := by
  rw [(ProcedureScope.bind_lexical h).ordered]
  intro q hit
  obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
  rw [ProcedureScope.installed_shape h member]
  exact input d member

end Vive.Core.Check.Working
