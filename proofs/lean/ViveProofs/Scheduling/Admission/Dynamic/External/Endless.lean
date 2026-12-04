-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Path

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Analysis (Infinite)
open ViveProofs.Divergence (Configuration Diverges)

namespace Physical

variable {p : Checked} {pol : RunPolicy} {driver : Provider.Oracle σ} {x y : Point σ}

abbrev Endless (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) := Infinite (edge p pol driver)

theorem live (d : Endless p pol driver x) (kept : Kept p x) :
    Diverges (Virtual.graph p) pol (supply p pol driver) (lift p x) := by
  let valid (v : Point σ) := ∃ y, Kept p y ∧ Endless p pol driver y ∧ lift p y = v
  apply Infinite.coinduct (live := valid) ⟨x,kept,d,rfl⟩
  rintro _ ⟨y,h,more,rfl⟩
  obtain ⟨z,move,tail⟩ := Infinite.tail more
  exact ⟨lift p z,move.lifts h,z,move.kept h,tail,rfl⟩

theorem alive (d : Diverges (Virtual.graph p) pol (supply p pol driver) (lift p x)) (kept : Kept p x) :
    Endless p pol driver x := by
  let valid (v : Point σ) := Kept p v ∧ Diverges (Virtual.graph p) pol (supply p pol driver) (lift p v)
  apply Infinite.coinduct (live := valid) ⟨kept,d⟩
  rintro y ⟨h,more⟩
  obtain ⟨v,go,rest⟩ := more.tail
  obtain ⟨z,move,rfl⟩ := retreat h go
  exact ⟨z,move,move.kept h,rest⟩

theorem continuous (kept : Kept p x) : Endless p pol driver x ↔
    Diverges (Virtual.graph p) pol (supply p pol driver) (lift p x) := ⟨fun d => live d kept,fun d => alive d kept⟩

end Physical

end ViveProofs.Scheduling.Admission.Dynamic.External
