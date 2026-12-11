-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Profiles

/-! Every instruction or parsed worker effect reads a finite sequence
    of launch decisions. The same tests partition the launch domain
    and determine agreement between configurations. -/
namespace Vive.Compiler.Service.Launch
open Vive.Runtime.Service (RunOptions)

inductive Query where
  | fixed
  | branch
  | allocator
  | bank (key : Key)
  | channel
  | cancel
  | submit
  deriving DecidableEq, Inhabited

@[inline] def Query.tests : Query → List Test
  | .fixed => []
  | .branch => [.flag .branch]
  | .allocator => [.flag .allocation]
  | .bank key => [.flag .allocation,.deny key]
  | .channel => [.flag .channelIO]
  | .cancel => [.flag .cancel]
  | .submit => [.flag .deliver,.flag .ack]

def Query.read (q : Query) (cfg : RunOptions) := q.tests.map (Test.response cfg)

theorem Query.answer {s : Domain} {q : Query} (ok : Ready s q.tests) (seen : s.has cfg) :
    q.read cfg = q.read s.value := by
  apply List.map_congr_left
  intro k mem
  have same := ok k mem cfg s.value seen s.contains
  cases k with
  | flag i => exact same rfl
  | deny key =>
    have asked : Test.flag .allocation ∈ q.tests := by cases q <;> simp_all [tests]
    have alloc : cfg.allocation = s.value.allocation := ok _ asked cfg s.value seen s.contains rfl
    simp only [Test.response,←alloc]
    cases on : cfg.allocation
    · rfl
    · exact same on

theorem Query.bank_agrees (h : (Query.bank key).read c = (Query.bank key).read d) :
    c.allocation = d.allocation ∧ (!c.allocation || c.deny == some key) = (!d.allocation || d.deny == some key) :=
  ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

end Vive.Compiler.Service.Launch
