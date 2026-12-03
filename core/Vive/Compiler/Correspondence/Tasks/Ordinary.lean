-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Account
import Vive.Compiler.Correspondence.Tasks.History.Runs
import Vive.Compiler.Correspondence.Tasks.History.Completion

/-! S-TASK-001. Each completed scope has a lexical account of its
    actual worker snapshots and answers under the Reference scheduler.
    Protocol.Receipt describes the interleaving, including individual
    launch decisions at each nested dispatch. -/
namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

theorem runs (cert : Certificate c p entry) (args : cert.provided v slots) :
    History.Runs p cert.body.proc slots (Account cert v) := ⟨fun r => account cert args r⟩

end Vive.Compiler.Correspondence.Tasks.Ordinary
