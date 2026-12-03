-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Environment
import ViveProofs.Renderer.Floating.Wiring.Restoring

/-!
# Matching synchronous responses and their published cells

A reply restores the slots prescribed by its status, including each
retained input. The conditions on response pairs are independent of
the kind of service. The logical and C handlers may be nondeterministic
and may change their environment. The correspondence pairs the two
sets of responses at the same initial and final environment.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Native.FloatingC.Hosted (Leaf)
open FrameOccupancy.Composition (Inputs)
open Vive.C.Scalar (Store)

variable {p : Checked} {u : Vive.C.TranslationUnit} {n sym : String}

structure Ready (a : Leaf p u n sym) (args : Slots) (cells : Store) : Prop where
  entry : FrameOccupancy.Composition.Inputs p.records a.proc.decl args
  aligned : Wiring.Cells a.handler.params args cells

structure Published (a : Leaf p u n sym) (args : Slots) (m : Memory) (out : Effect) (ret : Store) : Prop where
  same : out.mem = m
  size : out.slots.size = a.handler.params.length
  typed : Typed.Parameters p.records a.proc.decl (a.proc.decl.liveOnExit out.ok) out.slots
  carries : Wiring.Cells a.handler.params out.slots ret
  preserved : ∀ (i : Nat) v, a.proc.decl.args[i]? = some v → v.live → a.proc.decl.liveOnExit out.ok v →
    out.slots[i]? = args[i]?

structure Session (a : Leaf p u n sym) (env : Environment p σ) (args : Slots) (cells : Store) (m : Memory) (state : σ) : Prop where
  forward : ∀ {out final}, env.serve a.native args m state out final →
    ∃ ret, a.handler.Run env.toServices cells state out.ok ret final ∧ Published a args m out ret
  reverse : ∀ {ok ret final}, a.handler.Run env.toServices cells state ok ret final →
    ∃ out, env.serve a.native args m state out final ∧ out.ok = ok ∧ Published a args m out ret

end ViveProofs.Renderer.Floating.Hosted
