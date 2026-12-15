-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates
import Vive.Core.Native.MappedC.Bodies.Faults

/-! The public return test selects the worker proof. Accepting only
one permits a signed worker to unwind without publishing any stage. -/
namespace Vive.Compiler.Rendered.Aggregates
open Core Native.MappedC.Bodies
open C.Scalar (StatusTest)
variable {src low : Checked} {name symbol : String} {u : C.TranslationUnit}

abbrev Worker (src low : Checked) (name symbol : String) (u : C.TranslationUnit) : StatusTest → Type
  | .nonzero => Certificate src low name symbol u (some u.declarations)
  | .one => Faults.Image src name symbol u

namespace Worker

def context : {test : StatusTest} → Worker src low name symbol u test → Context
  | .nonzero,w => w.image.root
  | .one,w => w.group.root

def declaration : {test : StatusTest} → Worker src low name symbol u test → Proc
  | .nonzero,w => w.original.decl
  | .one,w => w.group.root.proc.decl

def keys : {test : StatusTest} → Worker src low name symbol u test → List Key
  | .nonzero,w => w.image.keys
  | .one,w => w.group.keys

def read (src low : Checked) (name symbol : String) (u : C.TranslationUnit) (choices : List Optimization.Worker) :
    (test : StatusTest) → Result (Worker src low name symbol u test)
  | .nonzero => inspect src low name symbol u (some u.declarations) choices
  | .one => Faults.inspect src name symbol u

end Worker
end Vive.Compiler.Rendered.Aggregates
