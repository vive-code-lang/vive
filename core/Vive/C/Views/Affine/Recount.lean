-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Model

/-! A contextualized header may capture a literal while its
    residual header reads the corresponding input parameter.
    The traversal after capture uses the same column count. -/
namespace Vive.C.Views.Affine

def Loop.recount (p : Loop) (lim : Limit) : Loop := {p with count := lim}

def adjust (p : Loop) (w : Worker) :=
  match w.fetch p.fallback with
  | some (.branch (.binary .lt _ (.load (.outer x))) ..) | some (.branch (.binary .le (.load (.outer x)) _) ..) => Limit.slot x
  | _ => p.count

end Vive.C.Views.Affine
