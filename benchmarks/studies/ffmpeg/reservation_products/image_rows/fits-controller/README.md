# FITS controller registration

The original R58 first revision moved FITS registration and control into checked procedures. Its FFmpeg and FFprobe acceptance ran on nine literal images, file and stdin, in both original 8.1.1 distributions. The final revision and its four-arm timing recipe were retained before the clock was run. All controller timing published here is fresh.

Preparation reuses the R57 SDKs, recompiles the same five FFmpeg registration units, and links the FFmpeg, FFprobe and registered AVCodec clients against the selected controller. It also builds the first controller revision for the original functional checks. The clocks compare the final controller, R57, the R57 row-only C substitution and upstream stock. They decode the same 512×512 Hubble FATE HDU and check every pixel.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build fits-controller \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 16
./benchmarks/bench study ffmpeg-port-fits-controller -- --cache "$CACHE" --job official-registered --rounds 7 --cpu 79
python3 -I benchmarks/studies/ffmpeg/reservation_products/image_rows/fits-controller/acceptance.py \
  --cache "$CACHE" --samples "$FATE_SAMPLES" --fetch --out acceptance.json
```

The source revisions are `14fd074027b4aa408127f3a89a60912f4a28b25f` and `6ea19c692a9309f72698a5e02bb043c5e6c4c1cd`. Preparation builds Core `29176212064cd86d664c2aeecfbbbe8a110623db` and runs the checked FITS package builder for each controller. The three-job default took 1.01 seconds. All eight jobs took 6.25 seconds across seven rounds. The 9-round confirmation put the final warmed codec at 1.100–1.103× stock, R57 at 1.063–1.065× and its C row substitution at 0.837–0.840×. See [the fresh measurements](results/xeon-8573c.json) and [the complete media acceptance](results/acceptance.json).

The signed-row follow-up includes the R57 substitution that this controller study uses as a control. [FITS signed-16 row performance #194](https://github.com/vive-code-lang/vive/issues/194).

With the R57 SDK and its historical compiler prepared, rebuilding the controller products took 3.42 seconds. A one-round run of all 8 jobs verified 28 complete arm outputs. See [the source-build receipt](results/source-replay.json).

Original FATE media are fetched from the URLs in [the input list](acceptance-inputs.json). FFmpeg patch context retains upstream terms. See [the FFmpeg licenses](../../../../../../ports/ffmpeg/upstream/licenses) and [project licensing](../../../../../../docs/licensing.md).
