# Public mixed contract adoption and fixture calibration

#342 N07 and #343 N07 retain their original Source recipes/S_UNSUPPORTED forecasts
in frozen CASES. S-OUTCOME-011 deliberately admits these closed public contracts;
maintained regressions check their declaring module's public schema. Native
compound helper entries still reject S_ENTRY. Private exposure and other profile
refusals remain checked. None is relabeled a new blind observation.

The original two-module fixture at `09350546d` admitted and emitted shared calls,
but inline emission exceeded the existing256-slot budget. Its forward helper
called the snapshot helper, and the caller called that snapshot helper again.
The calibrated forward helper directly returns its value; the caller still
passes through make/forward/copy, and copy retains its reset/snapshot checks.
This removes the redundant nested call without changing any manual input/value,
CASE recipe, ABI or compiler budget. Original Sources, shared emission and first
S_LIMIT receipt are retained with the development run. This is an informed
fixture calibration, not a compiler optimization or a new independent value test.

The first blind harness also expected an importer's scalar default API to expose
an unused library sum. Existing API scope correctly omits that body-only schema.
The reviewed test checks the defining library's API instead, preserving separate
scalar-API omission tests. Original harness and failure remain retained; no
production API behavior or dependency closure was changed to satisfy the test.
