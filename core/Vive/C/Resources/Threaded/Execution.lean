-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Run
import Vive.C.Resources.Threaded.Registry

/-! Execute a named helper, including its calls into the parsed
recursive walk. Origins give the actual addresses of descriptors
passed from ordinary helpers. Internal addresses come from the walker. -/
namespace Vive.C.Resources.Threaded

structure Symbols where
  walker : String
  cType : String
  name : String

structure Frame where
  layout : Geometry
  locations : Origins

def execute (r : Registry) (free : Retire) (frame : Frame) (labels : Symbols) (depth : Nat) (payload : Payload) := do
  let (prog,_) ← r.findWalker? labels.walker
  let system ← prepare prog r
  let plan ← (prog.active r).plan labels.cType labels.name
  let visit := call system free frame.layout frame.locations depth Parent.root
  plan.follow free visit payload

def run (unit_ : List String) (header : String) (frame : Frame) (labels : Symbols) (depth : Nat) (payload : Payload) := do
  let rt ← Header.read header
  execute (Vive.C.Resources.read unit_) rt.link frame labels depth payload

end Vive.C.Resources.Threaded
