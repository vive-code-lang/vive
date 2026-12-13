-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Walk

namespace ViveProofs.Libraries.Resident.KeySort.Install

open Vive.Core Reference Library IndexedSort
open Stable (Table index)
open Stable.Apply (Finished)

abbrev code := Stable.Apply.code none
abbrev Certificate (q : CheckedProc) := Body q code 3
abbrev args (w : Window) (ys : Storage) (id_ : Nat) (xs : Table) := Stable.Apply.args w ys id_ xs false

theorem worker (c : Certificate q) (start : w.first = 0) (valid : w.Valid data) (size : w.n ≤ xs.size)
    (plan : Stable.Plan w.n (index xs)) :
    Finished p pol m (3+13*w.n) (Machine.frame q (args w data id_ xs)) w (w.read data ∘ index xs) data
      (fun ys ts => args w ys id_ ts) xs :=
  Stable.Apply.run (p := p) none c (fun _ => start) valid size plan

end ViveProofs.Libraries.Resident.KeySort.Install
