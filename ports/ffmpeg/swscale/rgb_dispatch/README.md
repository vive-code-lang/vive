# Packed RGB dispatch

The selector converts two FFmpeg pixel descriptors into a byte permutation, narrow integer conversion, or wide component conversion. Its C adapter binds that result to the currently registered row function. A normal build with both RGB providers uses the [checked row workers](../rgb_shuffle/README.md).

The slice procedure decides when consecutive padded rows form one conversion and when each row needs its own call. For shifted 32-bit layouts, the raw destination owns the complete visible plane and its interior row padding. An AVFrame may own a longer region. A boundary pixel uses temporary backing if the selected worker would read or write past that region. If the source overlaps that boundary, the adapter keeps both views at their original relative offset during the call so the chosen worker sees the same earlier writes.

Run the functional comparison against separately built FFmpeg libraries:

```sh
python3 ports/ffmpeg/swscale/rgb_dispatch/check.py --stock STOCK_BUILD --vive VIVE_BUILD --link VIVE_LINK
```
