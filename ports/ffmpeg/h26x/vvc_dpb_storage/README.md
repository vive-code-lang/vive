# VVC decoded picture buffer storage

[storage.vive](storage.vive) reserves the first free DPB slot, acquires its
parameter sets, reference lists, motion table, progress and hardware resources,
and releases a partially initialized slot on failure. It calls the existing
reference-picture window calculation for both axes. Clear and flush share the
same flag and reference-release procedure.

The missing-reference path generates neutral pixels. Eight-bit pictures fill
each complete backing buffer, while wider pictures fill visible plane rows at
native endianness and preserve stride padding. Hardware pictures skip the
software fill. FFmpeg owns AVFrame and RefStruct storage, allocation pools,
optional hardware callbacks, and progress synchronization.

When the frame-buffer callback refused a request, FFmpeg 8.1.1 returned before
releasing the SPS and PPS. Its unref function also skipped slots without a
pixel buffer. The Surface allocator rolls back the slot after either metadata
or pixel allocation fails. [The native correction](native-pending-frame.patch)
preserves that ownership rule for builds using the native allocator.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_dpb_storage.build /tmp/vvc-storage/link
python3 ports/ffmpeg/h26x/vvc_dpb_storage/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC decoder, raw demuxer, output encoders and frame-CRC components
used by the upstream VVC tests. Select `--enable-libvive-vvc-dpb-storage` in
the Surface build. The check refuses each resource in acquisition order, then
retries the same slot and verifies its reference counts. Software concealment
runs at 8, 10 and 12 bits. The hardware-hook cases verify dispatch and
ownership without requiring a hardware decoder. The configured decoder runs
the maintained VVC FATE frame checks.
