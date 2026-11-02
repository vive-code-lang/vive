# VP9 superframe split and merge

The initial source `7cdedb274693155fae97d9ae0d3d909e37138f8a` installed the splitter and merger alongside corrected FFmpeg C behavior on allocation and property-copy failure. The selected source `9690e62a957281bad10784d3e28fb3f0f08194b6` replaced the separate checked merge-planning calls with one checked result. Both original port trees match the shared `8ea18a74` issuer's compiler modules and runtime.

`ffmpeg-port-vp9-initial-superframes` runs the installed AVBSF on 25 packed or 26 split packets for 2,048 repetitions. It separately runs complete FFmpeg split, merge and split/merge framecrc remuxes. The initial arms are upstream FFmpeg, corrected C and the first checked provider. `ffmpeg-port-vp9-selected-superframes` runs the 26-packet merge for 8,192 repetitions and a separate complete merge remux. Its arms are corrected C, the separate checked calls and the combined checked call.

The packet clock uses the original `av_packet_ref`, `av_bsf_send_packet`, `av_bsf_receive_packet`, `av_packet_unref` and `av_bsf_flush` schedule. A separate recording build emits each packet's metadata, side data and all payload bytes. Both upstream source origins use the original 9,475-byte `vp90-2-segmentation-sf-akiyo.webm`. Original allocation-failure, retained-reference and FATE grades are separate conformance evidence. [Public FATE input](https://fate-suite.ffmpeg.org/vp9-test-vectors/vp90-2-segmentation-sf-akiyo.webm)

`original.json.gz` contains the initial and selected timing cohorts. The fresh results cover both upstream source origins and include full-output checks. See the retained source's NOTICE for FFmpeg authorship and LGPL terms. [Build and run](../README.md)
