# IMX KLV packet framing

The registered IMX study counted instructions per receive with ordinary, ThinLTO and full-LTO builds. This case writes the real MXF essence key, 24-bit BER payload length and copied MPEG-2 data. It uses the registered API client's unaligned packet view at its 255/256 and 65,535/65,536 byte boundaries. Allocating the AVPacket, copying properties, public receive and LTO-specific integration costs remain in the original study. [Registered caller and expected key](../../../ports/ffmpeg/bsf/imx_probe.c) · [Checked framing](../../../ports/ffmpeg/bsf/imx.vive)
