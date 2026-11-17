# Effectful actuals to pure numeric templates — independent four-history gate

This packet uses existing S-INFER-003 Source and ordinary eager call evaluation.
No implementation change is presumed. All Source/history literals are frozen
before targets. Candidate's max[T] body is pure: numeric comparison and returns
only. It neither calls the provider nor captures its caller's effects. The manual
max_byte control has the same public API, caller expressions and guard locations.

Native behavior references the EXACT existing #444 trace/native.vive, trace.c
and trace.h, without modification/copying into this profile. The old trace host
and writer_actor are NOT linked: they would add unrelated ownership histories.
The provider is a standalone scalar module, with private trusted nounwind C
bw_arg_stamp. Its actual defining module must receive the existing native foreign
grant. Source binds arg_stamp through Result[Done0,Done0], never an unsupported
bare scalar provider prototype. Callback data0 is checked as Done0; ordinary
Source left/right helpers return compile-checked Byte17/33 after marking10/20.
Native callback refusal and malformed Byte are not stimuli of this old actor.

The unchanged trace.c appends actual tags to its eight-element buffer and reports
all tags plus overflow. Reset ONCE per public invocation, never between actuals
or repeated calls. Four is the longest expected prefix. Complete native JSON
includes bool, words, raw output and trace. Two canaries and high MAX-1 sentinel
separate trap/no-publication from successful33. Large literal data uses canonical
decimal strings; future harness exact int decoding is transport, not recomputing
expected traces or values. The old Reference stub returns0 without host effects:
Reference compares only bool/word/held0 and claims no native event observations.

Four independent histories:

1. Single gate0: left then right_before; true33, tags[10,20].
2. Two authored gate0 calls: true33, tags[10,20,10,20]. Sharing a checked instance
   must not memoize or eliminate evaluation of caller actuals.
3. Gate1 right_before: left's10 occurs, then Tiny1 traps before right's20; false,
   raw sentinel, tags[10]. Earlier work remains observable.
4. Gate1 right_after: left10, right20, then Tiny1 traps; false/raw sentinel with
   tags[10,20]. This trace DOES NOT show entry into pure max. No callee-entry or
   post-call marker is added, and no such claim follows from terminal counts.

All public inputs0/1 satisfy Gate. The deliberate Tiny conversion inside the
later actual causes the failure; numeric inference remains unchanged. Raw tag
and callback result contracts are retained. Existing checkPure walks closed
instance BODY closures, not backwards into caller actuals (Templates117–139).
Actual Source/API/Core admission must still precede execution; any contradiction
must be retained rather than assuming a new permission is required.

The bounded intended receiver has12 entry/mode strategy cells, separate native
and pure Reference Core graphs,16 Reference/32 native observations over both call
modes/O0O2 and24 owned ELFs. It may include one existing missing-grant refusal to
verify the actual declaring module. Repetitions are observations, not additional
histories. Core/API metadata and provider before/after identity are prerequisites,
not a native theorem. No resource actor, new production FFI/runtime, generic
purity expansion, lifecycle/error/adversarial provider, cost/token/performance or
whole-task gain follows. Original packets and immutable trace files remain intact.
