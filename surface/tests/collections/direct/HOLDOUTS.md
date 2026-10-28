# Independent instance holdouts

These programs and expected values are frozen before the explicit-instance
implementation. The D40 grammar rejected the new declarations. These remain
independent acceptance requirements; [execution evidence](README.md#surface-qualification)
is recorded separately.

`identities.surface.vive` assigns two different Surface resource identities to
the same `buffer<word>` representation. Initial zero-capacity vectors need no
storage; successful closure returns the original input. Changing the terminal
call to accept the other identity must reject even though Core would accept the
physical type. A finalizer selected for another resource and a second use of a
consumed source name must also reject.

`deque.surface.vive` deliberately uses FIFO operations. Its independent result
is `first + 64 * second`, so a last-in-first-out substitution fails asymmetric
cases. Initial capacities cover zero, growth from one, and rounded capacity
three. A successful Small conversion and a failing conversion distinguish
ordinary return from modeled trap cleanup. Public input guards run before
resource acquisition. `holdouts.json` contains literal expectations; do not
derive them from generated code.

The frozen `modules/entry.vive` imports `worker` and `mirror`, each with the same
private resource and binding names. Its two public wrappers use the four
identity expectations independently. Reaching a private owner through an
import must reject; passing one module's public domain to the other's function
without an explicit conversion must also reject. The two mutation controls are
in `holdouts.json`. Each resource and finalizer stays in its defining module.

Run inline and shared Surface lowering, actual Core admission, Reference and
native execution under both C compilers. Preserve an admitted mutation that
uses the wrong deque end, as well as source custody refusals. Native allocation
observers must report zero live blocks after returns and modeled traps. These
holdouts do not prescribe deque allocation counts: its slot backing differs
from a vector. The complete existing vector value/allocation/refusal oracle
remains unchanged and is still required. No token or runtime win follows from
passing these cases.
