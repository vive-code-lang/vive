# Request carriers and controller controls

Sealed DATA.json request_framing is canonical request JSON PLUS one LF, suitable
for retained request.json. PreparedWorker.request_bytes is canonical JSON WITHOUT
LF. A controller must compare the latter directly to canonical(case.request),
then retain request_bytes+LF and compare that separate object to request_framing.
Root's initial data-checker setup assumed no LF for the framed literal and failed;
no targets ran. The original setup failure is retained by Root. DATA is unchanged.

The future pure controller harness must distinguish these exact carriers. Frozen
ROOT-CONTROLS.json3885B/bloba23983dd3110798a82f869c54b64e3baba237b6f
provides G01–G08 before controller implementation: fresh roots and metadata
before target imports; exact4/8/3/3/2/1/1/2 accounting; whole W before writing;
actual write/receipt causes; forbidden unused-body work; first/secondary failures.

Controller source will be drafted separately, with stdlib-only top-level imports
and a small controller-only run_case/effects boundary for Root's fake harness.
No production callback, alternate worker or gate-controlled request hook is added.
Actual selection/authority remains external and unmet until Root binds it.
