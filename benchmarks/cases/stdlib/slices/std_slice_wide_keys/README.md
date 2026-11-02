# Stable cached sorting of full-width unsigned keys

The checked release workload sorts records with a separate 64-bit key and original serial number. The input distributions vary only the lowest byte, only the highest byte, three separated bytes, or a mixed full-width key. All arms clock only sorting the suffix. Each validates the entire stable record image and preserves original order on refused projection.

[Historical source and independent full-width patterns](../../../../../core/bench/slice-bound-sort/cached_wide.rs) · [Byte-pass planner and historical allocation results](../../../../../core/bench/slice-bound-sort/README.md)
