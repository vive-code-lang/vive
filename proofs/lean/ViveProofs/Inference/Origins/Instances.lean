-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Header
import ViveProofs.Inference.Templates.Request
import ViveProofs.Effects.Generation.Expansion

/-! A fresh template instance enters inference with its own parameters and the exact selected template as its source. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Persistence (signature)
open ViveProofs.Effects.Generation (lifted made_function step_iff)
open Inference.Templates (instantiate_iff lookup_ok)

private theorem instantiated {w : Work} {key : String} (shape : w.decl.value = .function w.function)
    (fresh : Elaboration.Templates.instantiate (ts.get! key) arg name = .ok w.decl)
    (path : w.path = (ts.get! key).path) (formals : names sig = written w.function)
    (installed : q.signatures[name]? = some sig) (body : Reads (infer w) q row z) : Registered ws ts row := by
  have spec := (instantiate_iff ..).mp fresh
  have key_ := spec.name
  rw [←key_] at installed spec
  apply registered body shape
  rw [signature_eq installed,formals]
  exact .instance_ (lookup_ok ts key fresh) path spec

def Registrations (ws : Array Work) (ts : Std.HashMap String NumericTemplate) (xs : Array Inferred) :=
  ∀ r ∈ xs, Registered ws ts r

private theorem resolve (reads : Reads (Instances.resolve units ts old req) q plan z)
    (prior : Registrations ws ts old.rows) : Registrations ws ts plan.rows := by
  unfold Instances.resolve at reads
  obtain ⟨_,_,_,reads⟩ := (reads_bind ..).mp reads
  obtain ⟨arg,_,_,reads⟩ := (reads_bind ..).mp reads
  cases hit : old.names[(req.template.text,arg)]? <;> simp only [hit,pure_bind] at reads
  case some name => cases reads; exact prior
  case none =>
    obtain ⟨d,_,make,reads⟩ := (reads_bind ..).mp reads
    have fresh := lifted make
    obtain ⟨fn,shape⟩ := made_function fresh
    simp only [shape,pure_bind] at reads
    obtain ⟨sig,_,args,reads⟩ := (reads_bind ..).mp reads
    obtain ⟨_,_,installed,reads⟩ := (reads_bind ..).mp reads
    obtain ⟨row,_,body,reads⟩ := (reads_bind ..).mp reads
    obtain ⟨_,_,_,reads⟩ := (reads_bind ..).mp reads
    cases reads
    intro r mem
    rcases Array.mem_push.mp mem with earlier | rfl
    · exact prior _ earlier
    · apply instantiated (key := req.template.text) (arg := arg)
        (name := req.template.text ++ "$instance" ++ toString old.names.size)
        (sig := sig) _ _ _ _ _ body
      · exact shape
      · exact fresh
      · rfl
      · exact formals_names args
      · cases installed
        simp

theorem expanded (steps : ViveProofs.Parser.Steps (fun plan => Reads (Instances.step units ts plan)) start q plan z)
    (prior : Registrations ws ts start.rows) : Registrations ws ts plan.rows := by
  induction steps with
  | done stop =>
    obtain ⟨_,rfl,_⟩ := (step_iff ..).mp stop
    exact prior
  | more first _ ih =>
    obtain ⟨_,read⟩ := (step_iff ..).mp first
    exact ih (resolve read prior)

end ViveProofs.Inference.Origins
