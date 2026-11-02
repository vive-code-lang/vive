# CAF indexed seeking

The original client's LCG picks an index entry and seeks to its timestamp plus one, alternating forward and backward. The fast case replays 256 requests on each recorded ALAC index size and checks the selected packet. The original timed client also reads the selected packet through FFmpeg. [Retained checked search](../format_shared/archive/caf_index.vive)
