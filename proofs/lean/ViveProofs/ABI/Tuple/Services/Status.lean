-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.StatusOnly
import ViveProofs.ABI.Tuple.Services.Safety

/-! A status-only exported function can refuse after the provider
    changes host state. The source and public calls have identical
    flags and final host state, and both preserve the caller store. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.ValueABI.Rendered.Services (Call Profiled)
open Vive.Core.Native.ScalarC.Hosted (Supplies catalog)
variable {svc : Service σ}

def Status (src : Vive.Core.Checked) (root : String) (n : Nat) (policy : Vive.Core.RunPolicy) (svc : Service σ)
    (w : Vive.Compiler.ValueABI.Words) (m : Vive.Core.Reference.Memory) (st : σ) (flag : Bool) (last : σ) :=
  ∃ inputs, Source src root n 0 policy svc w m st (some (flag,inputs)) m last

theorem flag_iff (law_ : Law src root n 0 false policy svc w m st dst caller f) :
    Returns f ok fields store last ↔ Status src root n policy svc w m st ok last ∧ fields = none ∧ store = caller := by
  constructor
  · intro done
    obtain ⟨obs,src_,sup⟩ := law_.c_to_source done
    rcases obs with _ | ⟨b,args⟩
    · cases sup
    obtain ⟨rfl,rfl,rfl⟩ := TupleResult.returned.inj (StatusOnly.delivered sup)
    exact ⟨⟨args,src_⟩,rfl,rfl⟩
  · rintro ⟨⟨args,src_⟩,rfl,rfl⟩
    obtain ⟨_,_,_,_,ran,sup⟩ := law_.source_to_c src_
    obtain ⟨rfl,rfl,rfl⟩ := TupleResult.returned.inj (StatusOnly.delivered sup)
    exact ran

theorem status_iff (c : Call src tgt root n 0 false action) (host : Supplies (catalog src) (responses svc)) :
    Returns (run c svc w dst caller st) ok fields store last ↔
      Status src root n policy svc w m st ok last ∧ fields = none ∧ store = caller :=
  flag_iff (correspondence c host (StatusOnly.objects c.public_.shape.outputs) (StatusOnly.ranges c.public_.shape.outputs))

theorem profile_status_iff (c : Profiled src tgt root n 0 false action) (macros : Preprocessor.Macros)
    (host : Supplies (catalog src) (responses svc)) :
    Returns (selected action macros svc (args w n) dst caller st) ok fields store last ↔
      Status src root n policy svc w m st ok last ∧ fields = none ∧ store = caller :=
  flag_iff (profiled c macros host (StatusOnly.objects c.cold.public_.shape.outputs) (StatusOnly.ranges c.cold.public_.shape.outputs))

end ViveProofs.ABI.Tuple.Services
