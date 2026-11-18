# Color spaces and transfer functions

Configure FFmpeg 8.1.1 with `--enable-libvive-csp` to route the public `libavutil/csp.h` APIs through Surface. The [tables](tables.vive) define luma coefficients, primary coordinates, white points and approximate transfer gammas. The C API returns permanent native pointers into these data.

[Primary matching](primaries.vive) compares the six RGB coordinates, then the two white-point coordinates, using FFmpeg's rational reduction after each operation. It selects the first standard whose sum of absolute errors is strictly less than `1/1000`. This preserves FFmpeg's choice when two standards use the same primaries. The extended V-Gamut descriptor is available by ID, and FFmpeg searches the standard set when converting coordinates back to an ID.

[Transfer curves](transfer.vive) implement the public scalar functions. [Display transforms](eotf.vive) apply luminance limits to three channels. Hybrid log-gamma uses the whole RGB triplet to recover display luminance, so its result depends on all three inputs. Function pointers returned by the public selectors remain callable through FFmpeg’s original ABI.

Use `make fate-color_utils` in a configured build to exercise FFmpeg's transfer-function reference. To compare metadata, exact-threshold matches, scaled rationals and special denominators:

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/csp/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-csp
```
