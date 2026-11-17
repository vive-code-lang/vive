/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/dovi_rpu.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void snapshot(const DOVIContext *s, int status)
{
    uint32_t state[] = {(uint32_t)status, s->cfg.dv_profile, s->cfg.dv_md_compression,
                        s->rpu_buf_sz, !!s->rpu_buf, 0, UINT32_MAX,
                        s->color == &ff_dovi_color_default, !!s->dm, !!s->ext_blocks};
    uint32_t size = sizeof(state) + sizeof(s->header);
    for (unsigned i = 0; i <= DOVI_MAX_DM_ID; i++) {
        if (s->vdr[i]) {
            state[5] |= 1U << i;
            size += sizeof(*s->vdr[i]);
            if (s->mapping == s->vdr[i])
                state[6] = i;
        }
    }
    if (s->dm)
        size += sizeof(*s->dm);
    if (s->ext_blocks)
        size += sizeof(*s->ext_blocks);
    fwrite(&size, sizeof(size), 1, stdout);
    fwrite(state, sizeof(state), 1, stdout);
    fwrite(&s->header, sizeof(s->header), 1, stdout);
    for (unsigned i = 0; i <= DOVI_MAX_DM_ID; i++)
        if (s->vdr[i])
            fwrite(s->vdr[i], sizeof(*s->vdr[i]), 1, stdout);
    if (s->dm)
        fwrite(s->dm, sizeof(*s->dm), 1, stdout);
    if (s->ext_blocks)
        fwrite(s->ext_blocks, sizeof(*s->ext_blocks), 1, stdout);
}

int main(void)
{
    DOVIContext s = {0};
    uint8_t header[9];
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned size = AV_RB16(header + 7);
        uint8_t *input = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!input || fread(input, 1, size, stdin) != size)
            return 2;
        if (header[0])
            ff_dovi_ctx_unref(&s);
        s.cfg.dv_profile = header[1];
        s.cfg.dv_md_compression = header[2];
        snapshot(&s, ff_dovi_rpu_parse(&s, input, size, (int)AV_RB32(header + 3)));
        av_free(input);
    }
    ff_dovi_ctx_unref(&s);
    return ferror(stdin) || ferror(stdout);
}
