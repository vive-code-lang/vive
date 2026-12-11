-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Low.Storage

/-! Initial alignment with the logical values implies alignment with
    the physical representation. Every discarded high bit belongs to
    a local whose actual C declaration has type uint32_t. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Reference Native
open Vive.C.Scalar
open Renderer.Workers (Aligned)
open ScalarC.Low (Certificate)
open ScalarC.Workers (binding)
open WordDemand (project narrow)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {s : Slots} {i : Nat} {v : Variable}

private theorem value32 (n : Int) (fit : CType.u32.Fits n) : (intWord n).toUInt32.toUInt64 = intWord n := by
  have rng : 0 ≤ n ∧ n ≤ 4294967295 := fit
  have wide : CType.u64.Fits n := by
    change 0 ≤ n ∧ n ≤ 18446744073709551615
    omega
  have eq := Workers.decoded n wide
  have lt : (intWord n).toNat < 2^32 := by omega
  apply UInt64.toNat_inj.mp
  simp [Nat.mod_eq_of_lt lt]

theorem aligned (cert : Certificate q w) (live : Aligned w addr store s) :
    Aligned w addr store (project cert.demand.mask s) := by
  refine ⟨fun hit => by simpa only [project,Array.size_mapIdx] using live.bound hit,?_⟩
  intro i v hit
  obtain ⟨_,alloc,read⟩ := live.object i v hit
  refine ⟨_,alloc,fun u got => ?_⟩
  rw [project,Array.getElem?_mapIdx] at got
  obtain ⟨val,seen,eq⟩ := Option.map_eq_some'.mp got
  cases val with
  | none => contradiction
  | some x =>
    obtain ⟨n,old,fit,payload⟩ := read _ seen
    by_cases small : narrow cert.demand.mask i = true
    · have ty := ScalarC.Low.mask_type (cert.declared ▸ small) hit
      have word := payload.2 (by rw [ty]; decide)
      simp [word,WordDemand.projectCell,WordDemand.stored,small,value32 n (ty ▸ fit)] at eq
      exact ⟨n,old,fit,eq ▸ word ▸ payload⟩
    · have equal : x = u := by cases x <;> simpa [WordDemand.projectCell,WordDemand.stored,small] using eq
      exact ⟨n,old,fit,equal ▸ payload⟩

end ViveProofs.Renderer.Low
