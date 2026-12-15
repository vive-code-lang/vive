-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Definitions
import Vive.C.Scalar.Foreign.Stage

/-!
# Synchronous services of mixed C workers

The private target symbol selects either an ambient numerical function
or a parsed adapter to an external word provider. Both receive the same
state, which can include the host’s rounding configuration and external
resources. For a word adapter the C stage is defined only when every
published store is initialized.
-/

namespace Vive.C.Floating.Hosted

open Scalar (Store Variable)

open Scalar.Foreign (Host)

/-- The raw provider may change controls even on refusal. Restore after
    the response without changing its status or staged outputs. -/
def protectedHost (raw : Host σ) (restore : σ → σ → σ) : Host σ :=
  fun name args before reply final =>
    ∃ after, raw name args before reply after ∧ final = restore before after

structure Services (σ : Type) where
  numeric : IEEE.Ambient.Formula.Host σ
  words : Host σ
  raw : Host σ
  restore : σ → σ → σ

def Services.provider (s : Services σ) (a : Scalar.Foreign.Handler) : Host σ :=
  if a.savesControls then protectedHost s.raw s.restore else s.words

inductive Handler where
  | numeric (adapter : Ambient.Handler)
  | words (adapter : Scalar.Foreign.Handler)

def resolve (texts : List String) (symbol : String) : Option Handler :=
  (Ambient.resolve texts symbol).map Handler.numeric <|> (Scalar.Foreign.resolveIn true texts symbol).map Handler.words

def Handler.params : Handler → List Variable
  | .numeric a => a.params
  | .words a => a.params

def wordCall (a : Scalar.Foreign.Handler) (service : Scalar.Foreign.Host σ) (cells : Store) (st : σ)
    (ok : Bool) (ret : Store) (final : σ) :=
  ∃ args r, a.capture cells = some args ∧ service a.symbol args st r final ∧ ok = r.ok ∧ a.finish cells r = some ret

def Handler.Run (h : Handler) (s : Services σ) (cells : Store) (st : σ) (ok : Bool) (ret : Store) (final : σ) :=
  match h with
  | .numeric a => a.Run s.numeric cells st ok ret final
  | .words a => wordCall a (s.provider a) cells st ok ret final

end Vive.C.Floating.Hosted
