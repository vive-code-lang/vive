-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Bound
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.Provenance
import Vive.Compiler.Check

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open Result Admission
open Codec.Issued (Parsed Form Bare)

def Separate (d : Proc) := d.nativeLeaf.isSome → d.isMethod = false

def Concrete (d : Proc) := Separate d ∧ d.floatFamily = false

theorem separate (h : Bare d) : Separate d := by
  rcases h with no|native
  · simp [Separate,no]
  · exact fun _ => native.2

theorem declarations (ran : Vive.Frontend.declarations modules = .ok p) : Parsed p.program := by
  obtain ⟨_,_,read⟩ := bind_ok ran
  exact Codec.Issued.linked read

theorem lexical (ok : Vive.Frontend.fromFiles files = .ok src) (mem : d ∈ src.program.procs) : Separate d := by
  obtain ⟨_,_,read⟩ := bind_ok ok
  exact separate ((declarations read) d mem)

private theorem role (ok : Concrete d) (same : contract q = declaredContract records d) : Concrete q := by
  have h := congrArg (fun a => (a.nativeLeaf,a.isMethod,a.floatFamily)) same
  have fields : (q.nativeLeaf,q.isMethod,q.floatFamily) = (d.nativeLeaf,d.isMethod,d.floatFamily) := by
    unfold declaredContract at h; split at h <;> exact h
  obtain ⟨leaf,rest⟩ := Prod.mk.inj fields
  obtain ⟨method,fmt⟩ := Prod.mk.inj rest
  unfold Concrete Separate;rw [leaf,method,fmt];exact ok

theorem checked (input : Parsed program) (done : check program = .ok g) (m : q ∈ g.procs) : Concrete q.decl := by
  obtain ⟨unit,prepared,rfl⟩ := check_prepared done
  have names := prepared_contracts prepared
  obtain ⟨bound,got,prepared⟩ := bind_ok prepared
  obtain ⟨⟨_,_⟩,_,prepared⟩ := bind_ok prepared
  cases prepared
  have owns := List.mem_map_of_mem (f := fun q : CheckedProc => contract q.decl) m
  rw [names] at owns
  obtain ⟨d,src,eq⟩ := List.mem_map.mp owns
  have mem : d ∈ bound.locals := by simpa [(bound_records got).2.1] using src
  obtain ⟨native,family⟩ := Codec.Issued.locals input got mem
  exact role ⟨separate native,family⟩ eq.symm

/-- A lexical method and a native provider are distinct declaration
    forms, even after elaboration and ordinary Core admission. -/
theorem fromFiles (run : Vive.Compiler.fromFiles files = .ok g) (member : q ∈ g.procs) : Concrete q.decl := by
  obtain ⟨_,_,done⟩ := bind_ok run
  obtain ⟨_,read,done⟩ := bind_ok done
  exact checked (declarations read) done member

end ViveProofs.Packages.Resolution.Roles
