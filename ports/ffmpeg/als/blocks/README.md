# MPEG-4 ALS audio blocks

`block.vive` expands the block-switching tree and reads each block's flags.
`residual.vive` decodes the prediction parameters, Rice or BGMC subblocks and
random-access warm-up samples. `predict.vive` turns residuals into PCM using
the long-term predictor and the PARCOR-to-LPC recurrence.

Independent and joint stereo channels run through `als_channel_group` in
`group.vive`. It reads and restores both members before applying their difference
signal. If one member fails, it clears the remaining samples in both planes.
Multichannel coding uses `als_block_read` and `als_restore` separately so the
decoder can undo inter-channel correlation between the two operations.

Each native PCM plane starts with `max_order` previous samples. The first
sample of the current block follows that prefix. PCM, predictor coefficients
and saved history use the host's byte order. The block's small configuration
and parameter records use little-endian words. `als_block_adapter.h` maps
these records onto FFmpeg's private decoder storage and commits the returned
bit cursor after each operation, including codec-reported errors.

Run the original FFmpeg partition and prediction functions against the checked
workers with a configured stock FFmpeg 8.1.1 build.

```sh
python3 ports/ffmpeg/als/blocks/check.py --stock "$FFMPEG_STOCK"
```
