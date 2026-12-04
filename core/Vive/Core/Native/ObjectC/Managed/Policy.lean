-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Run

namespace Vive.Core.Native.ObjectC.Managed
open C.Objects.Managed (Demand Permit Tree Output)
abbrev Log := List (Demand × Bool)

private def cons (d : Demand) (yes : Bool) (tail : Log) := if d.count > 0 then (d,yes)::tail else tail

/-- Each event is a genuine nonempty allocation request. The
    corresponding initialization label can also construct or free
    an empty descriptor without making such a request. -/
def requests (s : Tree α) (permit : Permit) : Log := (s.trace permit).filter (·.1.count > 0)

private def prepend (d : Demand) (ok : Bool) (x : Log × Output) := (cons d ok x.1,x.2)

def paths : Tree Output → List (Log × Output)
  | .leaf v => v.toList.map ([],·)
  | .choice d y n => (paths y).map (prepend d true) ++ (paths n).map (prepend d false)

theorem path (s : Tree Output) (hit : s.pick permit = some o) : (requests s permit,o) ∈ paths s := by
  induction s with
  | leaf v => simp [Tree.pick] at hit; simp [requests,Tree.trace,paths,hit]
  | choice d y n a b =>
    cases h : permit d <;> simp [Tree.pick,h] at hit
    · have mem := List.mem_map_of_mem (f := prepend d false) (b hit)
      apply List.mem_append_right
      simpa [requests,Tree.trace,h,List.filter_cons,prepend,cons] using mem
    · have mem := List.mem_map_of_mem (f := prepend d true) (a hit)
      apply List.mem_append_left
      simpa [requests,Tree.trace,h,List.filter_cons,prepend,cons] using mem

def policyFor (events : Log) : RunPolicy :=
  {maxElements := events.foldl (fun n (d,_) => max n (d.held+d.count)) 0,
   denyAttempt := (events.find? (!·.2)).map (·.1.attempt)}

/-- A source policy realizes each possible provider path. The
    checker tests the proposed allowance and denied attempt on
    the full tree, including the exact sequence of decisions. -/
def Realizable (s : Tree Output) := ∀ pair ∈ paths s,
  let response := Source.permit (policyFor pair.1)
  s.pick response = some pair.2 ∧ requests s response = pair.1
instance : Decidable (Realizable s) := by unfold Realizable; infer_instance

theorem reproduced (r : Realizable s) (hit : s.pick permit = some o) :
    let cfg := policyFor (requests s permit)
    s.pick (Source.permit cfg) = some o ∧ requests s (Source.permit cfg) = requests s permit :=
  r _ (path s hit)

end Vive.Core.Native.ObjectC.Managed
