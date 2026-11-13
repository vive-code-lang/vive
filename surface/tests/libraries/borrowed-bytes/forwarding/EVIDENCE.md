# Retained static byte-forwarding evidence

The [private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `byte-forwarding-runtime-20261113.tar.gz`:292 regular files,
1,745,761 logical bytes (423,642 compressed). Fresh download and normal restore
matched every member's bytes, modes and digests; the optimized saved reader passes.

```sh
python3 scripts/artifacts.py restore byte-forwarding-runtime --from release
root=.research-cache/evidence/pattern-in-scope/byte-forwarding-runtime-20261113
python3 -O "$root/review_saved.py" "$root"
```

The runtime guard is `1f6c56364`. The explicit baseline ran before the retained
compiler patch; the static candidate ran with that patch, subsequently committed
as `d4f2bd6e0`. The completed gate totals102 Reference/204 native:72/144 reused
CRC histories,24/48 separate Source-prefix observations and6/12 separate Core
prefix controls. The prefix control completed during the first partial attempt
and was verified/resumed exactly once, without rerunning or double counting.

The archive retains the first automatic declaration-host refresh and its owned
process-group cancellation, plus the separate emitted-import/output-base failure.
Successful runtime uses direct captured checked declaration metadata, not the
refreshing public CLI route. Actual Core tool identities match across phases.
This is not qualification of later Core builds or optimizer commits. Source
harness/diagnostic first failures remain alongside original inputs and forecasts;
no behavior answer was rewritten. The later informed no-count Source regression
is separately maintained in Git, outside these original runtime rows.

All42 native binaries were removed after consumers, retiring727,280 logical bytes.
The raw archive contains no binaries or machine cache/configuration trees. License
and notice files are included. Saved inspection executes no compiler or program;
public tools, source accounting, current-Core execution, native refinement and
whole-agent cost gates are separate. Original scratch evidence remains intact.
