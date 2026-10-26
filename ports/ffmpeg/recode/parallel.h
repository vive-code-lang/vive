/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_RECODE_PARALLEL_H
#define VIVE_FFMPEG_RECODE_PARALLEL_H
#include <stdbool.h>
#include <stdint.h>
struct ViveMediaInput;
struct AVIOContext;
struct AVFormatContext;
struct VPCommand {
    const char *input, *output;
    bool overwrite, xerror;
    int threads;
    struct ViveMediaInput *source;
#ifdef VIVE_ENCODE_TESTS
    const char *fail;
    bool trace;
#endif
};
void vp_capture_command(struct VPCommand *job);
void vp_bind_decoder_command(const struct VPCommand *job);
void vp_unbind_decoder_command(void);
#ifdef VIVE_ENCODE_TESTS
unsigned vp_fault_ordinal(unsigned *serial_count);
#endif
int vp_cancel_fd(void);
void vp_watch_pipe(struct AVIOContext *io);
bool vp_job(uint64_t limit, uint64_t *accepted, uint64_t *written);
bool vp_hflip_job(uint64_t limit, uint64_t *accepted, uint64_t *written);
bool vp_audio_job(uint64_t limit, uint64_t *accepted, uint64_t *written);
int vp_add_audio_stream(struct AVFormatContext *output);
#ifdef VIVE_RECODE_TESTS
struct AVPacket;
void vp_trace_mux(const struct AVPacket *packet);
#endif
bool vp_hflip_enabled(void);
#endif
