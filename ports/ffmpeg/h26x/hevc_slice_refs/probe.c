/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/golomb.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/mem.h"
#if VIVE_TEST_REFS
#include <hevc_slice_refs_adapter.h>
#define pred_weight_table ff_vive_pred_weights
#define decode_lt_rps ff_vive_long_refs
#else
#include "stock_refs.h"
#endif

static void message(void *context, int level, const char *format, va_list args)
{
    if (level <= av_log_get_level())
        vfprintf(stderr, format, args);
}

int main(void)
{
    static HEVCSPS sps;
    static SliceHeader sh;
    uint32_t h[9];
    av_log_set_callback(message);
    for (int i = 0; i < 32; i++)
        sps.lt_ref_pic_poc_lsb_sps[i] = (i * 277 + 31) & 1023;
    while (fread(h, sizeof(h), 1, stdin) == 1) {
        unsigned bytes = (h[2] + 7) / 8;
        uint8_t *src = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext gb;
        if (!src || fread(src, 1, bytes, stdin) != bytes || init_get_bits(&gb, src, h[2]) < 0)
            return 1;
        skip_bits_long(&gb, h[1]);
        if (!h[0]) {
            memset(&sh, 0x95, sizeof(sh));
            sh.nb_refs[L0] = h[4]; sh.nb_refs[L1] = h[5];
            sh.slice_type = h[6] ? HEVC_SLICE_B : HEVC_SLICE_P;
            sh.chroma_log2_weight_denom = h[7];
            sps.chroma_format_idc = h[3];
            int ret = pred_weight_table(&sh, NULL, &sps, &gb);
            int words[] = { ret, get_bits_count(&gb), sh.luma_log2_weight_denom, sh.chroma_log2_weight_denom };
            fwrite(words, sizeof(words), 1, stdout);
#define WRITE(field) fwrite(sh.field, sizeof(sh.field), 1, stdout)
            WRITE(luma_weight_l0); WRITE(luma_offset_l0); WRITE(chroma_weight_l0); WRITE(chroma_offset_l0);
            WRITE(luma_weight_l1); WRITE(luma_offset_l1); WRITE(chroma_weight_l1); WRITE(chroma_offset_l1);
#undef WRITE
        } else {
            LongTermRPS refs;
            memset(&refs, 0xa7, sizeof(refs));
            sps.long_term_ref_pics_present = h[3]; sps.num_long_term_ref_pics_sps = h[4];
            sps.log2_max_poc_lsb = h[5]; sps.used_by_curr_pic_lt = h[8];
            int ret = decode_lt_rps(&sps, &refs, &gb, (int32_t)h[6], (int32_t)h[7]);
            int words[] = { ret, get_bits_count(&gb), refs.nb_refs };
            fwrite(words, sizeof(words), 1, stdout);
            fwrite(refs.poc, sizeof(refs.poc), 1, stdout);
            fwrite(refs.used, sizeof(refs.used), 1, stdout);
            fwrite(refs.poc_msb_present, sizeof(refs.poc_msb_present), 1, stdout);
        }
        av_free(src);
    }
    return ferror(stdin) || fflush(stdout) != 0;
}
