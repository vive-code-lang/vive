# Projected package calls inside Source task workers

Frozen `4c586d830` fixes three manual outcomes before execution: Ok8, Ok24,
Ok24. Original normal package check refused vacant output slots inside a generated
worker. An uncommitted PackageEmitter-only trial then exposed the conservative
fault-marker refusal. A full Source-inlining alternative passed locally but was
not published. We adopted Jeff's factored fix `743482d48` instead.

At `77fa72c81`, the committed normal package regression passes all five commands,
three Reference and three actual pointer-native observations, actual runner and
supervisor exits 0. [Qualification](QUALIFIED.json) preserves exact receipts and
trial distinctions. The runner is part of `make test-core-packages`; default runs
are temporary, while `--output PATH` preserves reports and generated cache records.
No SDK or native thread-event/refusal gate is claimed by these three cases.

Fresh Linux packageCore build exits 0; 95 affected Source methods pass normally
and under optimized Python. The general package, mixed-body and independent-oracle
scripts exit 0, preserving their original cohorts, ownership/UTF8/history and
negative trap cases separately. These aggregate scripts retire per-case temporary
products; their logs are not expanded raw qualifications. Latest full 2,837
precedes this package intake. Raw release retention is next.
