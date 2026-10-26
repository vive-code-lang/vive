/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_BSF_H
#define VIVE_FFMPEG_BSF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bsf_chomp(const uint8_t *, size_t, uint64_t *);
bool vive_bsf_prefix(const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_bsf_prepend(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

struct AVBSFContext;
struct AVPacket;
bool vive_bsf_filter_chomp(uint64_t, uint64_t *);
bool vive_bsf_filter_dump(uint64_t, uint64_t *);
int ff_vive_bsf_run(struct AVBSFContext *, struct AVPacket *input, struct AVPacket *output,
                    unsigned all, bool (*filter)(uint64_t, uint64_t *));

bool vbsf_receive(uint64_t, uint64_t *, uint64_t *);
bool vbsf_chomp(uint64_t, uint64_t *);
bool vbsf_prefix(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vbsf_allocate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbsf_props(uint64_t, uint64_t, uint64_t *);
bool vbsf_fill(uint64_t, uint64_t, uint64_t *);
bool vbsf_forward(uint64_t);
bool vbsf_unref_input(uint64_t);
bool vbsf_unref_output(uint64_t);
#endif
