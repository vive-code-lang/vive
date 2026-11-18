# Installing separable filters

[The checked planner](axes.vive) installs the luma and chroma tables for one
direction. It chooses coefficient precision and alignment for the consuming
worker, resolves bicublin independently for the two planes, and arranges each
horizontal table before constructing the next one. A vertical luma table can
request a cascade while chroma still needs initialization. A hard error in
that second call takes precedence.

FFmpeg exposes four sets of typed table and position pointers. The adapter
passes the selected set to its registered coefficient constructor. The [axis
constructor](../filter_plan/README.md) supplies those tables when enabled.
Checked horizontal workers consume row-major coefficients. Original AVX2
workers can request their shuffled representation. The native MMXEXT code
allocator remains a separate provider.

The same planner sizes and attaches the four error-diffusion buffers and
sets the chroma workspace offsets. Compare all four live tables, retained
partial tables, and recursively allocated scaling stages against stock with
the [public filter differential](../filter_plan/check.py).
