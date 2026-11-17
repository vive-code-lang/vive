# Scaler row storage and filter chains

`windows.vive` computes the source interval and ring capacity for each
vertical filter. As slices arrive it appends their rows to the current
window or starts a new window. `storage.vive` owns the order in which the
row tables and paired row allocations are created and released. U and V
share an allocation because FFmpeg's vertical scaler can read them together.

`chain.vive` installs the optional input conversion, luma and chroma
horizontal passes, vertical output and optional gamma stages. Refusing an
allocation or stage constructor unwinds the partially installed chain.
The C adapters bind FFmpeg's typed pointers, allocate memory and call its
registered stage constructors.

From the checkout run `python3 ports/ffmpeg/swscale/slices/check.py --stock
STOCK --vive VIVE --link LINK` with the configured build directories. The
check compares resumable output frames, row pointer offsets, and allocation
and release events with the pinned FFmpeg implementation. Each allocator
call is refused in turn for gray, RGB, YUVA and half-float contexts.
