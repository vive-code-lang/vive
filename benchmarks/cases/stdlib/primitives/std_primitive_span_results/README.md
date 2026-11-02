# Checked results host calls

The range-offset study invokes one read view, one writable byte view and two result words. Its rotating inputs reproduce successful and refused external calls. Read-only views may alias, while every nonempty write/result range is exclusive. Functional checks distinguish refusal before entry from a refusal or fault after a byte has been written. [Historical clock](../../../../../core/bench/read-span/timing/range_clock.c) · [Matched placements and allocation boundaries](../../../../../core/bench/read-span/RANGES.md)
