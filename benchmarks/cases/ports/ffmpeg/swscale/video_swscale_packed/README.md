# Packed swscale bands

Each call converts 31×4 pixels using the public checked image converter. RGB24/RGBA rows exercise groups of four and a three-pixel tail. Gray expansion and RGBA luma conversion exercise separate map bodies. The golden files contain independent stock rawvideo output. [Source](../../../../../../ports/ffmpeg/swscale/image.vive) · [Original study](../../../../../../ports/ffmpeg/swscale/README.md) · [Oracle and replay](../video_swscale_common/README.md)
