# AVC hardware encoder parameters

FFmpeg's VAAPI, Vulkan and D3D12 H.264 encoders call the same parameter constructor. `parameters.vive` chooses profile constraints and level, derives picture order and cropping, writes VUI and HRD, sets the initial buffering-period SEI and chooses PPS entropy and transform modes. It uses the shared H.26x aspect ratio, clock and colour rules and the registered AVC level selector.

The C adapter projects FFmpeg's pixel descriptor, codec options and raw parameter records. The constructor clears SPS and PPS on entry, including for unsupported input, and touches buffering-period state only when timing SEI is enabled. The individual encoder implementations own their slice construction and physical device submission.

Enable `--enable-libvive-hw-encode-avc` in a build with an H.264 Vulkan, VAAPI or D3D12 encoder. Run the differential against two similarly configured builds:

```sh
python3 ports/ffmpeg/h26x/hw_encode_avc/check.py /path/to/native-build /path/to/surface-build
```

The check compares the entire typed state, diagnostics, and H.264 Annex B bytes with FFmpeg's original constructor and level table. Four generated I_PCM pictures also exercise the registered software decoder with independently known 8- and 10-bit samples, including cropping and buffering-period SEI. These tests require the encoder objects and the software decoder; they run without a physical encoding device.
