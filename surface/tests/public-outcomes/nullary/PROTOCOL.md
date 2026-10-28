# Nullary input guards before effects

This corpus adapts Jeff/Mogball's reviewed `a34d1a4b` packet. The peer developed
these holdouts after his isolated optimization; we freeze them before applying
it locally. They are visible development controls, not held-out agent tests.

The proposed change retains the exported tag upper bound, then skips dispatch
only when the **entire outcome transport has one word**. A nullary variant in
a mixed sum still requires the original payload and inactive-padding checks.
No ABI, language rule, declared input, custody or foreign grant changes.

The [34 cases](cases.json) preserve the earlier physical fixture's twenty
boundary cases, add all four valid pairs of unused first/last Signal tags, and
put five invalid values at each position. Values are 2, 3, 255, 2^63 and 2^64-1.
Every invalid tag traps before the worker, leaves result sentinels untouched,
performs no file operation and finalizes nothing. Mixed Result/Report bounds
and padding remain independently observed between those two Signal inputs.

Run direct and forwarded entries in both emitters through actual Core admission,
Reference, GCC/Clang O2 and ASan/UBSan: 136 Reference and 544 native observations.
Deliberately move either Signal guard after the resource body in all four arms.
Those admitted controls must still trap according to Reference while native
file observations detect five unintended events, for 16 native detections.
Do not confuse correct final output with absence of forbidden effects.

Also retain the existing public-outcome matrix and its invalid-tag, active-field,
padding and nominal-copy controls. For wholly nullary one-, three- and five-tag
interfaces, preserve bounds even when the body ignores the input. Compare the
real five-event Defra policy's generated source before/after; smaller generated
Core/C is not a native binary or application-speed result.

Core tools must come from one recorded build. Keep the patch, local execution,
peer timing and earlier records at their actual revisions. Do not rerun or
relabel peer Callgrind observations as local measurements. Paired D37/C36's
existing input validation contracts remain unchanged.
