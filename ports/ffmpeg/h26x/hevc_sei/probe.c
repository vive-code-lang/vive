/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include <stdio.h>
#include <string.h>

#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavcodec/hevc/ps.h"
#include "libavcodec/hevc/sei.h"

static void dump(const void *bytes, size_t count)
{
    const uint8_t *p = bytes;
    static const char digits[] = "0123456789abcdef";
    for (size_t i = 0; i < count; i++) {
        putchar(digits[p[i] >> 4]);
        putchar(digits[p[i] & 15]);
    }
    putchar(' ');
}

int main(void)
{
    HEVCParamSets ps = {0};
    HEVCSPS sps = {0};
    HEVCSEI sei = {0};
    uint8_t header[8];
    av_log_set_level(AV_LOG_QUIET);

    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        int size = AV_RB32(header + 4);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext bits;
        int ret;
        if (!data || fread(data, 1, size, stdin) != (size_t)size)
            return 2;
        if (header[0] & 128) {
            ff_hevc_reset_sei(&sei);
            memset(&sei, 0, sizeof(sei));
            /* Preserve unassigned fields when a short message updates only a prefix. */
            memset(&sei.picture_hash, 0x5a, sizeof(sei) - offsetof(HEVCSEI, picture_hash));
            sei.active_seq_parameter_set_id = 2;
        }
        sps.vui.frame_field_info_present_flag = header[1] == 2;
        ps.sps_list[2] = ps.sps_list[15] = header[1] ? &sps : NULL;
        if (init_get_bits(&bits, data, size * 8 - header[3]) < 0)
            return 2;
        skip_bits_long(&bits, header[2] * 8);
        ret = ff_hevc_decode_nal_sei(&bits, NULL, &sei, &ps, header[0] & 127);
        printf("%d %d ", ret, get_bits_count(&bits));
        dump(&sei.picture_hash, sizeof(sei) - offsetof(HEVCSEI, picture_hash));
        dump(&sei.common.mastering_display, sizeof(sei.common.mastering_display));
        dump(&sei.common.content_light, sizeof(sei.common.content_light));
        dump(&sei.common.alternative_transfer, sizeof(sei.common.alternative_transfer));
        dump(&sei.common.ambient_viewing_environment, sizeof(sei.common.ambient_viewing_environment));
        printf("%u ", sei.common.unregistered.nb_buf_ref);
        for (unsigned i = 0; i < sei.common.unregistered.nb_buf_ref; i++) {
            const AVBufferRef *ref = sei.common.unregistered.buf_ref[i];
            dump(ref->data, ref->size);
        }
        putchar('\n');
        av_free(data);
    }
    ff_hevc_reset_sei(&sei);
    return ferror(stdin) || ferror(stdout);
}
