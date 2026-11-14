# Custom C symbol correction

The first full receiver at9e0c4ab71 passes all20 default-symbol bundles/C callers,
then exits1 when the custom name citrus reaches Core's existing namespace fence.
Core exports require ASCII C identifiers starting vive_. The original frozen
61835b376 CASES/CONTRACT retain their incorrect citrus assumption; no Source/C
fixture or numerical expected value changes. This corrects a design/harness
assumption, not Core's constraint.

Use vive_citrus for the positive custom-symbol case. Keep unprefixed citrus as a
negative case and reject it before tools. The existing Core/pointer ABI, default
vive_entry and fourteen literal calls remain unchanged. The first saved report is
/tmp/vive-native-library-runtime-403/report.json, outer1, with40ownedELFs retired
604544logical/655360allocated. A later runtime uses a fresh directory; it does
not relabel that first attempt or add numerical holdouts.
