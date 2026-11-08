# Independent recipe checker

The controls in [recipe-controls](recipe-controls/README.md) were frozen before
the recipe. A separate agent then authored the checker without reading the
recipe. Root reviewed the checker, corrected its fake command's binary from
`git` to the selected `/usr/bin/git`, and bound the known recipe at
`d9c1a46e9b68db5e95041372b8dfdcc1c66479d1`. These are source-review corrections
before execution; the original unbound edition remains retained privately.

`check_recipe.py` executes only the selected recipe buffer with fake Git,
independent complete expected values and inert protocol payloads. It covers
116 ordinary refusals, 53 batch refusals, four process-result rows at both
admission stages, six copy controls and adjacent complete positives. A guard
failure or incidental exception cannot count as a passing refusal. Reports
preserve the first failure and all effects observed before it.

No captured source, worker, policy, helper or query executes. Capture, encoding,
network, real processes and writes during the checks are forbidden. Source/data
are rechecked afterward; the report is written outside the repository. Normal
and optimized Python checks and real read-only metadata intake are separate
gates. This document records source review, not their results.

The historical recipe checks payloads against Git blob identities because its
frozen qualification contract requires that additional corruption check. This
does not select a normal installer integrity framework. Git, its executable,
configuration and process behavior remain trusted. A future normal-tool path
must choose and document its own Git-reference/framing boundary separately.
