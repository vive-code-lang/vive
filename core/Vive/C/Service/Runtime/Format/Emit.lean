-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Verify

/-!
# Printed fields of the parsed runtime reporters

The three array loops fit the initialized journal when the
receive count is valid. Publication emits the observed literal
or null. These results describe the fields of the JSON report.
-/
namespace Vive.C.Service.Runtime.Format

theorem values (h : Certificate files true) (q : Queue) (used : q.received ≤ q.journal.sent.length) :
    channel files q = some (report q) := by
  have get := (h.output rfl).1
  simp only [channel,h.selected,bind,Option.bind,get]
  exact Spans.correct used

theorem printed (h : Certificate files true) (p : Publication) : publication files p = some p.observed := by
  have get := (h.output rfl).2
  simp only [publication,h.selected,bind,Option.bind,get]
  exact Display.correct

end Vive.C.Service.Runtime.Format
