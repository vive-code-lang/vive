# Scaling consecutive slices

The public `sws_scale` entry and FFmpeg slice workers use the same checked
dispatcher. It validates planes and chroma row boundaries, orients signed
strides, prepares opaque alpha and XYZ input, and invokes the format-specific
converter or the separable filter scheduler. [Dispatch](dispatch.vive)

A cascade passes the interval each child produced into the next child.
Two counters locate new rows in the intermediate images. They count from
the first or last physical row according to the caller's delivery order.
FFmpeg 8.1.1's fragmented gamma path can read earlier intermediate rows and
pass its absolute output cursor as a slice height. It can return `EINVAL`
after partially writing the destination. Its non-gamma path only selected
the children on complete input, so a fragmented Bayer conversion could enter
an uninitialized scaler.

A Bayer demosaicer needs neighbouring rows and handles the two image edges
separately. A fragmented Bayer cascade assembles the mosaic in the parent
context's reusable input scratch before running that stage. A complete
mosaic goes straight to its first child. Other cascades can deliver new
output as soon as a child produces it.

Run `check.py --stock STOCK_BUILD --vive CHECKED_BUILD --link VIVE_LIBRARIES`.
The pixel and alpha cases compare whole destination allocations against
unmodified FFmpeg. The fragmented cascade cases compare visible pixels and
returned rows against an independently rendered full frame. For bottom-up
separable filtering the control reverses both whole-frame views, preserving
the native filter's rounding phase.
