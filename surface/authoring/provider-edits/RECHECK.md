# Candidate: reuse checked facts only for an identical closure

The complete baseline spends about three quarters of elapsed time on four
provider captures. Two captures initially check declarations; two only need to
establish that those same source facts are still current. Test a cheaper final
recheck before making it the default.

Use Core's existing `Vive.Values.readInput`, with a smaller `Syntax` import, to
reload **every** canonical path and exact source text in traversal order. Retain
the accepted source-count/byte limits, immediate byte reread, domain-separated
revision and full comparison with the original checked closure. Reuse the
original interface only after that comparison succeeds. A source-only envelope
contains no interface and cannot serve as declaration evidence on its own.
Changed source, imports or equal-byte symlink targets must refuse. The loader is
Core's implementation; do not reimplement import scanning in Python.

Keep the checked recheck as the default and expose the candidate only as an
internal explicit option. Both modes still perform four fresh loader queries
across inspect/apply, hold the existing build/query and edit locks, refresh the
appropriate Lean dependency and retain publication/durability semantics. There
is no persistent metadata cache, compiler binding or atomic multi-file snapshot.
The compiler/foreign/test/intent boundaries remain explicit in actual replies.

Before selection, require:

1. Equal source identities and full public replies between modes on unchanged
   inputs, including CRLF, unused imports and transitive source traversal.
2. Stale refusal for private body changes, restored mtime, unused imports,
   equal-byte symlink retargets before/staged/inspection checks, and mutations
   after the loader returns. Malformed/missing/oversized envelopes refuse.
3. Existing real-provider transaction controls in both modes, including a
   competing-process conflict, crash before replace and failed directory fsync.
4. The previously frozen pure-owner and real-file histories through normal
   emission, with checked Core admission and unchanged observable results.
5. A matched full edit-to-object comparison on one source/tool base, balanced
   seeded rounds, full stage and context accounting, identical artifacts and no
   skipped failures. Include dependency refresh and all four queries in both
   modes. Historical baseline timings retain their original pins.

Keep this optimization in Surface tools. It changes no source-language rule,
Core API or native ABI. Paired specs need compatibility review rather than a
new language admission. Performance alone cannot justify removing a refusal or
weakening the frozen resource fixtures.
