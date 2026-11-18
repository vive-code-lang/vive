# VVC CABAC syntax

The decoder starts each slice or tile with 378 adaptive contexts. [Initialization](state.vive)
selects the I, P or B probability table, applies the slice QP and installs
each context's two estimates and adaptation rates. An independent entry point
owns its arithmetic cursor and Rice history.

[Bin decoding](bins.vive) shares truncated binary, fixed-length and two
Exp-Golomb forms. Its only entropy inputs are a context-coded decision, a
bypass bit and the arithmetic terminator. The [H.26x arithmetic
engine](../hevc_cabac/) supplies those primitives when enabled. [Partitions](partitions.vive)
handles neighbor availability, context selection and split direction.
[Filter and transform syntax](filter.vive) covers SAO, ALF, coded-block flags
and QP deltas. The prediction and residual packages consume the same context
numbering and bin operations.

Run `python3 ports/ffmpeg/h26x/vvc_cabac/check.py STOCK CHECKED SAMPLES` to
compare the registered workers. The direct reader records every probability
state, the arithmetic cursor, syntax results and refused reinitializations.
The outer check decodes the independent VVC FATE pictures.
