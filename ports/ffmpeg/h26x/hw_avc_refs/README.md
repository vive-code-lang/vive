# Default AVC reference lists

[Surface](order.vive) orders short-term references for the Vulkan and VAAPI encoders. P pictures use descending frame numbers. B pictures group past and future references by picture order. When the two B lists coincide and contain at least two pictures, the worker swaps the first two elements of the second list. The adapter maps the resulting indices back to the original picture objects.

With both SDKs enabled in the combined build, compare the actual list builders on a CPU.

```sh
python3 ports/ffmpeg/h26x/hw_avc_refs/check.py "$OUT/stock" "$OUT/vive"
```

The Xeon comparison matched 12,992 reference indices per backend across shuffled buffers of up to 16 pictures. The candidate also preserves the sole entry in a singleton B list. The upstream function swaps that entry with an uninitialized second entry and crashed on this input in the probe. The singleton assertion therefore runs on the candidate. The client invokes the host list builders without encoding a hardware frame.
