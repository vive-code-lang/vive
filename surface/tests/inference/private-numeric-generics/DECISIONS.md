# Initial numeric-template contract

Root adopts `[T]` as explicit private opt-in for one numeric-domain binder.
Unmarked helpers retain existing monomorphic inference. All template parameters
must explicitly use T with value access; the result is exactly T. The ordinary
body supports scalar expressions/statements and pure scalar Source calls.
Direct ordinary callees require explicit parameter contracts so instantiation
cannot retroactively choose another helper's monomorphic signature. Public,
provider, framed, forwarding, owning, host/view and effectful templates are outside
this initial profile. Existing signed-profile restrictions still apply.

Each call has a fresh T variable shared only by that occurrence's arguments and
result context. Later ordinary result context may determine T; unresolved calls
refuse, and distinct nominal domains never unify merely because bounds agree.
After grounding, every demanded exact (defining declaration, nominal domain)
instance is checked as an ordinary closed body. Body literals do not select a
call's type; one valid instance cannot mask another invalid body. An unused
template refuses because it has no checked closed instance. This is bounded
closed instantiation, not a theorem over every possible future numeric domain.

Before expansion, the original resolved call graph must be acyclic and satisfy
existing depth12. Limits:16 instances per template,64 across the checked graph,
16384 cumulative cloned syntax nodes and4096 call requests. Charge a new request
before allocating its inference cell, and a new instance before cloning/checking.
Repeated occurrences share checked instances but remain distinct call sites;
existing emission expansion128/slot256/instruction8192 limits still apply.
These are initial safety budgets, not measured optima or performance promises.

Generated names cannot be authored identifiers. Each checked clone retains its
original declaration, binder substitution and requesting function/path/sites.
Inspection marks generated instances; context retains one authored body rather
than multiplying it across substitutions. Public APIs and native entry authority
remain concrete. Template-target editing and package/cache freshness require
separate qualification; standalone success cannot establish them.

The frozen CASES/CONTRACT remain original forecasts. The phase-A parser and
fail-closed environment checkpoint at dc74ca7/8ab10 has build0 and7focused methods0;
its deliberate execution refusal is superseded only by the complete instance
mechanism. Phase-A test migration preserves original authored history in Git.
Core factoring's original S_LIBRARY failure and additive Result-protocol control
remain separate. No native/template runtime, full suite, size/speed or whole-agent
ratio is claimed by this pre-target contract selection.
