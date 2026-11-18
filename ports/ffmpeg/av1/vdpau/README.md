# AV1 picture submission through VDPAU

The registered [Surface driver](driver.vive) selects the profile, constructs a picture with its references, and assigns tile ranges across complete or split groups. It shares the AV1 [array conversions](../hardware_arrays.vive) with other hardware backends. The [adapter](av1_vdp_adapter.h) projects codec fields into the SDK structure and submits borrowed packet bytes through FFmpeg’s VDPAU helpers.

On Linux, configure FFmpeg 8.1.1 with the VDPAU development headers. The combined builder enables the backend when pkg-config finds `vdpau`. Run the following comparison with a pristine source tree, a configured FFmpeg build, and the directory containing `vdpau/vdpau.h`.

```sh
python3 ports/ffmpeg/av1/vdpau/check.py --source "$SOURCE" --build "$BUILD" \
  --headers "$HEADERS" --out "$OUT" --cc clang
```

The CPU probe calls both registered callback tables against the same SDK types. It compares all picture bytes, tile offsets, profile and level, provider call counts and returned statuses for 128 inputs. It covers missing references, grain, split tile groups, invalid formats and driver errors. Device decoding requires a VDPAU-capable GPU.
