# VVC picture parameter sets

The registered reader and writer share [the picture syntax](pps.vive). It
resolves a sequence parameter set and reads, writes or infers each field
using FFmpeg's bit cursor and trace callbacks. [Picture geometry](geometry.vive)
handles conformance and scaling windows, explicit and repeated tiles, rectangular
slices and their subpicture membership. The C adapter projects FFmpeg's named
PPS and SPS members and keeps the temporary slice coordinates.

The private PPS stores signed scaling offsets in 32 bits and explicit tile row
indices in 16. The checked and native implementations also reject an explicit
zero tile-index delta, which would assign overlapping slices to one tile.
FFmpeg 8.1.1 truncates the first two values and logs an error on the third
while still accepting and re-emitting the overlapping slices.

Run `python3 ports/ffmpeg/h26x/vvc_cbs_pps/check.py STOCK CHECKED SAMPLES
--corrected-native NATIVE` with configured FFmpeg build directories and a
VVC FATE sample tree. The probe compares partial parses, limited writer buffers,
derived field values and exact wire records. The stream checks rewrite complete
access units with `vvc_metadata` and decode the edited streams against upstream
frame references.
