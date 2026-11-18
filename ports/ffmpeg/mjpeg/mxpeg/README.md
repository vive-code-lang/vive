# MxPEG decoder

The registered decoder reads JPEG markers in `decode.vive` and delegates each DQT, DHT, SOF and SOS to the shared JPEG readers. MxPEG also carries per-macroblock updates. A COM marker supplies the current mask and its dimensions. `mask.vive` accumulates the mask until every byte is complete. The frame controller maintains two reference frames, checks their plane layouts, and reports an output only when its macroblocks are ready.

`check.py --stock "$stock" --link "$link" --work "$scratch"` compares the original and checked controllers on consecutive key and delta packets, including partial mask and frame allocations. Upstream's `fate-mxpeg` decodes the original Mobotix recording on the public path.
