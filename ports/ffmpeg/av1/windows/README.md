# AV1 on Windows

DXVA2, D3D11VA, D3D11 and D3D12VA use the same checked [picture projection](picture.vive). It writes the 912-byte Windows SDK `DXVA_PicParams_AV1` record, including reference maps, tile dimensions, packed flags and film grain. The adapter borrows FFmpeg's typed syntax records and asks the active Direct3D context for surface indices.

The [submission path](submission.vive) borrows a packet when it contains the complete tile grid and appends discontiguous groups to the decoder's cache. It publishes `DXVA_Tile_AV1` descriptors with offsets into those bytes. Legacy decoders pad the bitstream to a 128-byte boundary within the available driver buffer. D3D12 submits the original length. If a writable mapping is too short, the checked path releases it and returns an error. A failed legacy submission also restores the original unpadded input length for retry.

Enable `--enable-libvive-av1-windows` in a Windows FFmpeg build with the AV1 decoder and the selected graphics APIs. The SDK and emulator qualification covered x86, x86-64 and ARM64. Each target ran 4,096 generated callback histories and all four registrations for 385 pictures from 19 upstream recordings. The recordings supplied 449 tile groups, including 64 partial groups. Comparisons with stock FFmpeg cover picture and tile records, input bytes, reference lookups, mapping and publication order, return codes and failed submissions.

The x86-64 FFmpeg and ffprobe executables also ran under Wine. Both builds registered the same three graphics APIs and reported the same 348 packets. All four pixel formats reached device creation and returned the same failure on the headless host. Physical Windows GPU output and performance remain unverified.

On a Windows workstation with an AV1-capable graphics driver, run the [hardware decode comparison](../../upstream/hardware_decode.py) to compare downloaded CPU-visible pixels from the stock and checked builds.

```sh
python ports/ffmpeg/upstream/hardware_decode.py build STOCK_BUILD stock-frames.exe
python ports/ffmpeg/upstream/hardware_decode.py build CHECKED_BUILD vive-frames.exe
python ports/ffmpeg/upstream/hardware_decode.py compare --decoder av1 --device-type d3d11va --pixel-format d3d11 --stock stock-frames.exe --vive vive-frames.exe --work RESULTS INPUT.ivf
```
