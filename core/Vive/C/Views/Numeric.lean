-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Variables
import Vive.C.Floating.Parser
import Vive.C.Floating.Exact

/-!
Evaluate a parsed IEEE calculation in a mixed byte worker. The condition is tested before allocating a result. The bit carrier occupies a word slot of the declared width.
-/

namespace Vive.C.Views.Numeric

open Vive.C.Floating (Platform Fragment)

def reference : Platform := Floating.ExactPlatform.canonical

def compute (f : Fragment) (platform : Platform) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let get := lookup vars s
  if let some label ← Floating.redirect get f.branch then return (label,s)
  let result ← f.rhs.eval platform get
  return (f.next,← putWord vars s f.dst (toWord result))

def targets (f : Fragment) : List String := f.next :: (f.branch.map Prod.snd).toList

end Vive.C.Views.Numeric
