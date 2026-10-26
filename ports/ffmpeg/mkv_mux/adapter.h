/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MKV_MUX_ADAPTER_H
#define VIVE_MKV_MUX_ADAPTER_H

#include <libavformat/avformat.h>

int vive_mkv_sink_open(AVFormatContext *out);
int vive_mkv_sink_packet(AVFormatContext *out, AVPacket *packet);
int vive_mkv_sink_trailer(AVFormatContext *out);
void vive_mkv_sink_close(AVFormatContext *out);

#endif
