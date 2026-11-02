# Inputs and source notices

The Vive port, benchmark code, the early seven-callback patch and the recorded predictor events are Vive project materials. The repository's Apache 2.0 license with the LLVM exception applies to original contributions. The FFmpeg integration patches preserve their upstream source context and notices.

The 20 elementary streams come from the original deterministic Vive/FFmpeg qualification. The 320×192 Baseline, High and High 10 inputs are the original 48-frame streams under `ports/ffmpeg/results/h264-idct/streams`. The MBAFF, lossless x264 and field inputs reuse the existing project fixtures. The remaining eight retained streams preserve the original encoded bytes. Two additional SPS depth variants reuse the 9-bit stream and the original `with_depth` writer. Only the SPS fields differ.

The original pixel and stream generators are `ports/ffmpeg/h264_idct_bench.py`, `ports/ffmpeg/h264_idct_blocks_check.py`, `ports/ffmpeg/h264_pred_check.py` and `ports/ffmpeg/h264_pred_streams/`. The lossless 4:2:0 input used unmodified x264 core 142 at `450cf7ae2592ee0cb474bcefedf90c9911605e26`. The lossless 4:2:2 input used x264 core 164. The compressed fixtures encode project-generated pixel patterns. The encoder programs retain their respective upstream licenses.

The decoder comes from FFmpeg's public `n8.1.1` source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Its notices and license texts are retained by the source archive and under `ports/ffmpeg/upstream/licenses/`. No FFmpeg or x264 binary is distributed with these studies.
