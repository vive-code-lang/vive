# H.264/HEVC NAL framing

The three shapes match the original extraction workload: 24 clean bytes, 8,192 clean bytes, or 8,192 bytes with 40 leading emulation-prevention sequences. Clean filler varies within the original 5–255 range. The planner returns both raw bytes consumed and decoded RBSP length. The historical timer also covered the borrow/copy decision, optional unescaping and bit-length calculation. [Caller shapes](../../../../../../ports/ffmpeg/h264_nal_check.py) · [Original timing and scope](../../../../../../ports/ffmpeg/h264_nal.md)
