/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/hevc/hevcdec.c"
#include <stdio.h>

static HEVCContext decoder;
static AVFrame frame;
static uint8_t storage[3][48 * 192], canonical[48 * 192];

static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    char message[520];
    vsnprintf(message, sizeof(message), fmt, args);
    printf("%d:%s", level, message);
}

/* Supply the decoded pixels in display order and hash only the coded area.
 * Poison row gaps, unused chroma samples and bytes outside the plane view. */
static void fill(int index, int width, int height, int wide, int negative, int corrupt)
{
    uint8_t *base = storage[index];
    const int stride = (width << wide) + 6 + 2 * index;
    size_t n = 0;
    memset(base, 0xa5, sizeof(storage[index]));
    frame.linesize[index] = negative ? -stride : stride;
    frame.data[index] = base + 2 + (negative && height ? (height - 1) * stride : 0);
    for (int y = 0; y < height; ++y) {
        uint8_t *row = frame.data[index] + y * frame.linesize[index];
        for (int x = 0; x < width; ++x) {
            int sample = 1 + (x * 191 + y * 337 + index * 617) % 4095;
            if (wide) {
                AV_WN16(row + 2*x, sample);
                AV_WL16(canonical + n, sample);
                n += 2;
            } else {
                row[x] = canonical[n++] = sample;
            }
        }
    }
    av_md5_sum(decoder.sei.picture_hash.md5[index], canonical, n);
    if (corrupt)
        decoder.sei.picture_hash.md5[index][5 + index] ^= 0x41;
}

static int verify(void)
{
#if defined(CONFIG_LIBVIVE_HEVC_FRAME_OUTPUT) && CONFIG_LIBVIVE_HEVC_FRAME_OUTPUT
    return ff_vive_verify_picture(&decoder, &frame);
#else
    return verify_md5(&decoder, &frame);
#endif
}

int main(void)
{
    const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P,
        AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV444P12, AV_PIX_FMT_GBRP16 };
    const int sizes[][2] = { {0,0}, {1,1}, {3,0}, {0,5}, {17,9}, {31,33}, {64,32}, {65,15} };
    const int corrupt[] = { 0, 1, 2, 4, 7 };
    unsigned trial = 0;
    decoder.avctx = avcodec_alloc_context3(NULL);
    decoder.md5_ctx = av_md5_alloc();
    ff_bswapdsp_init(&decoder.bdsp);
#if HAVE_BIGENDIAN
    /* One reusable decoder receives varying synthetic sizes and signed
     * strides. Give its swap row room for the largest case up front. */
    av_fast_malloc(&decoder.checksum_buf, &decoder.checksum_buf_size, sizeof(storage[0]));
    if (!decoder.checksum_buf)
        return 2;
#endif
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(diagnostic);
    frame.format = AV_PIX_FMT_NONE;
    if (verify() != AVERROR(EINVAL))
        return 1;
    for (unsigned f = 0; f < FF_ARRAY_ELEMS(formats); ++f) {
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(formats[f]);
        int components = desc->nb_components, wide = desc->comp[0].depth > 8;
        frame.format = formats[f];
        for (unsigned d = 0; d < FF_ARRAY_ELEMS(sizes); ++d)
            for (int planes = 0; planes <= components; ++planes)
                for (int neg = 0; neg < 2; ++neg)
                    for (unsigned m = 0; m < FF_ARRAY_ELEMS(corrupt); ++m) {
                        int w = sizes[d][0], h = sizes[d][1];
                        decoder.avctx->coded_width = w;
                        decoder.avctx->coded_height = h;
                        decoder.poc = 23 - (int)trial;
                        frame.width = FFMAX(0, w - 2);
                        frame.height = FFMAX(0, h - 1);
                        frame.crop_left = frame.crop_bottom = 1;
                        memset(frame.data, 0, sizeof(frame.data));
                        for (int p = 0; p < planes; ++p)
                            fill(p, p ? w >> desc->log2_chroma_w : w,
                                 p ? h >> desc->log2_chroma_h : h, wide, (neg + p) & 1,
                                 corrupt[m] & (1 << p));
                        int expected = corrupt[m] & ((1 << planes) - 1) ? AVERROR_INVALIDDATA : 0;
                        int result = verify();
                        if (expected != result) {
                            fprintf(stderr, "case %u: expected %d, got %d\n", trial, expected, result);
                            return 3;
                        }
                        printf("%u %d %d %d %d %d %d %d\n", trial++, formats[f], w, h,
                               planes, neg, corrupt[m], result);
                    }
    }
    av_freep(&decoder.md5_ctx);
    av_freep(&decoder.checksum_buf);
    avcodec_free_context(&decoder.avctx);
    return 0;
}
