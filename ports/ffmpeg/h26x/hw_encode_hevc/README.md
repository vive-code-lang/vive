# HEVC hardware encoder parameters

FFmpeg’s VAAPI, D3D12 and Vulkan HEVC encoders use the same CPU procedure to
build their VPS, SPS and PPS. [parameters.vive](parameters.vive) selects the
profile constraints and level, sets the coding and transform geometry, derives
cropping, and describes uniform or explicit tile sizes. It calls the shared
[hardware encoder VUI rules](../hw_encode.vive) for the clock, sample aspect
ratio and colour fields.

The native adapter projects FFmpeg’s typed configuration, pixel format and
output records. FFmpeg’s existing level-selection API returns the descriptor
used in diagnostic messages; enable the [checked level provider](../levels)
to run its Surface implementation. CBS serializes the three resulting NAL units.
The platform encoder submits the picture to its device.

Build matched encoder configurations, enabling `--enable-libvive-hw-encode-hevc`
and its header and archive paths in the candidate. At least one of
`hevc_vulkan`, `hevc_vaapi` or `hevc_d3d12va` must be registered to run:

```sh
python3 ports/ffmpeg/h26x/hw_encode_hevc/check.py "$NATIVE_BUILD" "$SURFACE_BUILD"
```

The probe checks the actual registered object and compares the complete raw
parameter structures, diagnostics and errors against the original constructor
and its level selector. It serializes parameter sets through CBS and reads the
resulting Annex B units back. Device submission requires a platform exposing
an HEVC encoding queue.


The four small [slice fixtures](slices.json) came from x265 3.5+115-3cf6c1e53.
They use a neutral 64×64 picture and a textured 62×58 crop at 8 and 10 bits.
The test replaces x265’s parameter NALs with the constructor output and compares
all raw planes. The retained plane checksums were independently measured through
Apple VideoToolbox on M5 Max. x265 used 32×32 CTUs, 8×8 minimum CUs, fixed QP
26, one IDR, and disabled SAO, temporal MVP, WPP, sign hiding and strong
intra smoothing.
