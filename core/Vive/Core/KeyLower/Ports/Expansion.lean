-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Ports
import Vive.Core.Check.ProviderOrigin
import Vive.Core.ExclusiveSlices.Generation

/-! Byte-map declarations always use the formal arguments prescribed by their descriptor. A leading byte view keeps the declaration outside exclusive-child lowering. -/
namespace Vive.Core.KeyLower.Ports
open Result

open Check ExclusiveSlices

def Coherent (d : Proc) := ∀ spec, d.byteMap = some spec → d.floatFamily = false →
  ports d = mapPorts spec ∧ (children d).isEmpty

abbrev All (ds : List Proc) := ∀ d ∈ ds, Coherent d

theorem Coherent.plain (h : d.byteMap = none) : Coherent d := by simp [Coherent,h]

private theorem mapped (spec : MapSpec) (n o loc : String) (v : Bool) : Coherent (spec.elaborate n o loc v) := by
  intro other found _
  have map_ : (spec.elaborate n o loc v).byteMap = some spec := by
    cases ip : spec.inPlace <;> simp [MapSpec.elaborate,MapSpec.procedure,ip,Id.run]
  cases Option.some.inj (map_.symm.trans found)
  refine ⟨map_ports _ _ _ _ _ _,?_⟩
  cases ip : spec.inPlace <;> simp [children,MapSpec.elaborate,MapSpec.procedure,ip,Id.run] <;> rfl

private theorem staged (h : StagedResults.expand d = .ok q) : q.byteMap = d.byteMap := by
  simp only [StagedResults.expand,pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h; rfl

private theorem inputs (h : ValueInputs.expand d = .ok q) : q.byteMap = d.byteMap := by
  obtain ⟨_,before,h⟩ := bind_ok h
  have out := staged before
  simp only [pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h; exact out

theorem expand (done : Admission.expandInput false d = .ok q) : Coherent q := by
  simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte] at done
  split at done
  · rename_i spec repr
    split at done
    · rename_i family
      cases done
      simp [Coherent,family]
    cases done
    exact mapped spec d.name d.origin d.location d.isPrivate
  apply Coherent.plain
  rw [inputs (of_mapError done)]
  assumption

theorem parallel (input : All p.procs) (done : parallelProviders p [] = .ok q) : All q.procs := by
  intro v hit
  obtain ⟨d,mem,shape⟩ := parallel_origin done _ hit
  cases shape with
  | body eq => rw [eq]; exact input d mem
  | forward _ _ _ _ _ _ _ made =>
    obtain ⟨_,_,_,_,_,rfl⟩ := made
    exact Coherent.plain rfl

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) : Coherent v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases kind <;> cases done <;> exact Coherent.plain rfl

private theorem generated (h : ∀ spec, d.byteMap = some spec → d.floatFamily = false → False) (run : atSource site (ValueInputs.addGenerated d ns) = .ok q) : Coherent q := by
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok (of_mapError run)
  cases done
  exact fun s m f => (h s m f).elim

private theorem guard_ {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : ¬c ∧ next = .ok v := by
  split at done <;> first | contradiction | exact ⟨by assumption,done⟩

private theorem optional (flag : Bool) (a b : Proc) (first : Coherent a) (second : Coherent b) :
    All (if flag then [a,b] else []) := by
  cases flag <;> simp [All,first,second]

set_option maxHeartbeats 1200000 in
private theorem group_ports (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Coherent d) : All group.members := by
  simp only [lowerProc,pure_bind] at run
  have run := (guard_ run).2
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    simp only [All,Group.members,List.mem_singleton,forall_eq]
    exact plain
  rename_i children_
  have keep : ∀ spec, d.byteMap = some spec → d.floatFamily = false → False :=
    fun s mapped family => children_ (plain s mapped family).2
  have run := (guard_ run).2
  split at run <;> try contradiction
  obtain ⟨spans,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨worker,hdr,run⟩ := bind_ok run
  have first : Coherent worker := by
    split at hdr
    · apply generated _ hdr
      exact keep
    · cases hdr
      exact fun s m f => (keep s m f).elim
  obtain ⟨windows,_,run⟩ := bind_ok run
  split at run
  · cases run
    simp only [All,Group.members,List.mem_singleton,forall_eq]
    exact first
  split at run <;> cases run
  all_goals
    simp only [All,Group.members,List.forall_mem_cons]
    refine ⟨first,?_,?_⟩
    · exact Coherent.plain rfl
    first | refine ⟨Coherent.plain rfl,?_⟩ | skip
    exact optional _ _ _ (Coherent.plain rfl) (Coherent.plain rfl)

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : All p.procs) : All q.procs :=
  generation done input (fun made => Coherent.plain made.mapped)
    (fun _ _ run => edit run) (fun mem run => group_ports run (input _ mem))

end Vive.Core.KeyLower.Ports
