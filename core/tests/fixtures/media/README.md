# Media examples for compiler regressions

These small inputs isolate compiler behavior that surfaced while porting FFmpeg. The original Vive procedures and benchmark callers are preserved at the revision used to extract the fixtures. Change a fixture when its compiler test needs a different input. The archived media corpus contains the original codecs and filters. [Original workers](https://github.com/vive-code-lang/vive/tree/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/ports/ffmpeg) · [Original callers](https://github.com/vive-code-lang/vive/tree/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/benchmarks/cases/ports/ffmpeg) · [Archived media corpus](https://github.com/vive-code-lang/vive/tree/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg)

| Input | What the compiler test observes |
| --- | --- |
| [JPEG inverse DCT](idct.vive) | A bounded table lookup and two ordered reductions. The [native comparison](../../integration/loop_affine/rank.py) includes partially written blocks on refusal. |
| [Opus header](opus.vive) | Four return values from a header window, including the channel count after editing a captured instruction. [Optimizer tools](../../integration/optimizer_tools.py) |
| [PCM packet](pcm.vive) | The six PCM and D-Cinema maps called by a packet. [Map discovery](../../integration/checked_optimizer/OrderedMaps.lean) changes the instruction layout and edits a mask. |
| [Planar 4:2:0 to RGB0](planar.vive) | The forward integer conversion with its [plane bounds](planar_planes.vive) and [color and pixel stores](planar_color.vive). The [lane test](../../integration/typed_lanes/map_windows.py) pads two stock rows, checks the odd final pixel and shortens each view. The [call analysis](../../integration/loop_plans/CallAccess.lean) checks how a callee's accesses project into the caller. |
| [PNG row](png.vive) | Five unfilter modes in nonzero-offset windows and refusal before a short output is modified. [Byte-window conformance](../../../bench/byte-windows/Reference.lean) |

The [loop report test](../../integration/loop_report.py) inspects the selected plans for the packet and planar band under their export roots. Run the loop tests from the repository root with `./dev check loops`. The PNG case is included in `make spec-conformance`.
