# Core team's guarded comparison client

Jeff's Core team supplied this exact 1,713-byte source against public `9d66244a`.
It adds four ingress guards and two consumed-result guards to the original stored
choice. Their reported experiment compared 20 inputs and four provider behaviors
under optimized and sanitizer Clang, with the nine original outer observations.
Those are peer results, not a fresh local run or the new lossless matrix.

The retained source is 455 tokens under both pinned tokenizers. Its imports
expect `choice.vive` and `handles.vive` beside it. A local replay must stage the
source with those original modules or deliberately rewrite the two import paths
in an ignored artifact directory; do not edit Core's active source tree.

This matches the selected numeric guards more closely than the original
404-token control. It still reports one scalar/refusal outcome, so it does not
replace the lossless manual control with distinct error/trap observations and
finalizer policy. Preserve both controls and their evidence scopes.
