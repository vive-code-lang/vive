# Pure scalar prelude before one terminal task scope

This unexecuted packet proposes removing the complete-function-body restriction
from the existing bounded scalar-child profile. It uses ordinary bindings,
assignment, a scalar branch and a zero-based count loop before exactly one
terminal top-level scope. Current Source admission is forecast to refuse with
`S_SCOPE: scalar task scope must be the complete function body`; no compiler,
parser, model, Core or native execution was performed for this packet.

The six independent manual contexts cover zero/nonzero iteration, final derived
captures, branch reassignment, repeated scalar captures, asymmetric routing,
prelude conversion failure, postjoin intermediate overflow and a raw public
input refusal. Successes are 16/20/13; three traps publish no words. Source's
repeated `captured` value still requires a fresh physical capture per occurrence.
The ordered result uses `2*foreground+background+prefix`, not a commutative sum.

Two separate native-only controls require actual pthread EAGAIN after a valid
prelude, and prelude-trap precedence when that same refusal adapter is armed.
The former is represented Err0/outer true[1,0]; the latter remains outer false.
Reference is not claimed to inject native launch refusal. Required launch/worker/
join phases are prospective: results/status do not establish actual event counts.

Only closed pure scalar prelude work is proposed. Keep the existing one child,
one foreground call, immediate await and scalar terminal tail. No prelude early
return, owners/providers/views/hosts, extra launch, nested scope, general task
value or new default/runtime grant follows. The original scalar-pair packet is
unchanged; this is six new prelude contexts reusing its arithmetic/scope reasoning.
No token/performance win, native proof or general concurrency is claimed.

The development extension now qualifies atf6775c9fb:12Reference/32native observations, including launch-refusal/setup-trap precedence. See [qualification](QUALIFIED.json) and [status](STATUS.md). The earlier full2773 run predates this extension. Original CASES.json forecasts remain immutable.
