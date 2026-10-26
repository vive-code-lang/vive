/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AIFF_H
#define VIVE_AIFF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

enum AiffCodec { AIFF_S8=1, AIFF_S16BE, AIFF_S24BE, AIFF_S32BE, AIFF_S16LE, AIFF_U8, AIFF_F32BE, AIFF_F64BE };
enum AiffMode { AIFF_SEEKABLE, AIFF_STOCK_PIPE, AIFF_FINITE_PIPE };
struct AiffInfo {
    uint64_t kind, codec, channels, rate, frames, tag, bits, align, layout_channels, data_start, data_size;
    char *text[4]; /* title, author, copyright, comment; owned until aiff_clear */
};
typedef bool AiffPacket(void *ctx, const struct AiffInfo *info, const uint8_t *data,
                        size_t size, uint64_t pos, uint64_t pts, uint64_t duration);
/* Start with zeroed info and clear it on either outcome. Data is borrowed for
 * one callback. Position counts from FORM, PTS and duration count PCM frames. */
const char *aiff_demux(FILE *input, struct AiffInfo *info, AiffPacket *packet, void *ctx);
const char *aiff_mux(FILE *raw, FILE *dest, enum AiffMode mode, uint64_t codec, uint64_t channels,
                     uint64_t rate, uint64_t preferred_tag, uint64_t source_layout, const char *const text[4]);
void aiff_clear(struct AiffInfo *info);
bool vive_aiff_requested(int argc, char **argv);
int vive_aiff_command(int argc, char **argv);
#endif
