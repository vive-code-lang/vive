-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program
import Vive.C.Scalar.Motion.Produced

/-! A parsed provider adapter copies particular staged words on
    each return edge. These words are initialized after the call.
    An ordinary worker takes precedence over a provider adapter. -/
namespace Vive.C.Scalar.Motion

abbrev Providers := String → Option Foreign.Handler
def unavailable : Providers := fun _ => none

/-- Parse each definition once and use the same precedence as
    Foreign.effect for each call site in the function. -/
def providers (defs : List String) : Providers :=
  let handlers := defs.filterMap Foreign.Parser.read
  if handlers.isEmpty then unavailable else
    let workers := defs.filterMap fun t => (Parser.parseWorker t).map (·.name)
    fun sym => if workers.contains sym then none else handlers.find? (·.name == sym)

def supplies (handler : Option Foreign.Handler) (ok : Bool) (slot : Nat) :=
  handler.any fun h => ((h.writes ok).lookup slot).isSome

def delivers (offer : Providers) (a : Address) (site : Invocation) (label : String) (key : Place) :=
  (site.referent a (a key)).any fun i =>
    decide (∀ ok : Bool, site.exit ok = label → supplies (offer site.symbol) ok i = true)

def defines (offer : Providers) (w : Worker) (b : Block) (label : String) (key : Place) :=
  match b with
  | .call site => delivers offer w.address site label key
  | _ => produces w b label key

end Vive.C.Scalar.Motion
