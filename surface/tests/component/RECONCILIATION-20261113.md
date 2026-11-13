# November 13 Source checkpoint reconciliation

The first broad run after counted Words and std.words exits1:1902 methods,
four failures. All four reproduce with the exact prior `456c5f342` count module
executed in memory; every other compiler/tool source remains byte-identical to
that baseline. No checkout source or production behavior was changed by that
control. Its four failures distinguish pre-existing expectations from the new
counted-Word admission. Original frozen fixture files remain unchanged.

- Full-word count admission (#389) supersedes the old 32-bit count refusal;
  raw operation literals still enforce their own ceiling and CONTROL rejects counts.
- Normal readonly export groups admit views; standalone execution still rejects
  them and edit access still refuses the readonly export group.
- Inspection finishes with an independently owned reply. Check nested mutation
  isolation rather than Python dictionary identity.
- Defined static word forwarding retains the target's explicit view access.
  Removing that target access still rejects. The old holdout packet remains frozen.

The four updated modules pass26 methods in normal and optimized Python. Original
broad/control failures are saved in `/tmp/vive-word-composition-stable-components.log`
and `/tmp/vive-word-stale-baseline.log`; focused passes in
`/tmp/vive-stale-test-reconciliation{,-optimized}.log`. The broader rerun exits0 with all1902methods passing in239.936seconds;
its separate log is `/tmp/vive-word-composition-stable-components-second.log`
and its saved outer status is the adjacent `.exit` file. These are test maintenance, not new language admission,
Core/native qualification or a new interpretation of old successful receipts.
