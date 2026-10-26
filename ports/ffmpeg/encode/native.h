/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_ENCODE_NATIVE_H
#define VIVE_FFMPEG_ENCODE_NATIVE_H

#include <stdbool.h>
#include <stdint.h>
#include <libavformat/avformat.h>

typedef bool VeJob(uint64_t limit, uint64_t *frames, uint64_t *packets);
int ve_run_job(const char *input, const char *output, bool overwrite, bool xerror, int threads,
               uint64_t limit, VeJob *job, const char *refusal);
bool ve_open_encoder_stream(const AVStream *stream, AVRational time_base,
                            enum AVChromaLocation chroma, uint64_t *out);
bool ve_open_format_input(AVFormatContext **ctx, const AVInputFormat *format);
bool ve_close_format_input(AVFormatContext *ctx);
bool ve_recode_error(const char *site, int rc);
#endif
