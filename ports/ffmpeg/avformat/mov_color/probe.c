/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

void colr_probes_read(void);
void colr_probes_write(void);
void colr_bytes(const uint8_t *data, size_t size);

#if defined(COLR_READ)
#include "libavformat/mov.c"

static void read_case(unsigned target, const char tag[4], int declared, unsigned physical, unsigned variant)
{
    AVFormatContext *fc = avformat_alloc_context();
    AVStream *st = target == 1 || target == 3 || target == 4 ? avformat_new_stream(fc, NULL) : NULL;
    MOVContext c = { .fc = fc, .cur_item_id = target == 1 ? -1 : 43 };
    HEIFItem item = { .item_id = 43, .st = target == 3 ? st : NULL };
    HEIFItem *items[] = { &item };
    MOVAtom atom = { .size = declared };
    FFIOContext io;
    uint8_t data[24] = { 0 };
    const uint16_t ids[] = { 1, 0, 3, 22, 65535 };
    const int prior = variant & 1;

    if (target == 2 || target == 3) { c.heif_item = items; c.nb_heif_item = 1; }
    memcpy(data, tag, 4);
    AV_WB16(data + 4, ids[variant % 5]);
    AV_WB16(data + 6, ids[(variant + 2) % 5]);
    AV_WB16(data + 8, ids[(variant + 4) % 5]);
    data[10] = variant & 1 ? 0xff : 7;
    for (int j = 11; j < sizeof(data); j++) data[j] = j * 13 + variant;
    ffio_init_read_context(&io, data, physical);
    if (st) {
        st->codecpar->color_primaries = AVCOL_PRI_BT2020;
        st->codecpar->color_trc = AVCOL_TRC_SMPTE2084;
        st->codecpar->color_space = AVCOL_SPC_BT2020_CL;
        st->codecpar->color_range = AVCOL_RANGE_JPEG;
        if (prior) {
            AVPacketSideData *sd = av_packet_side_data_new(&st->codecpar->coded_side_data,
                &st->codecpar->nb_coded_side_data, AV_PKT_DATA_ICC_PROFILE, 3, 0);
            memcpy(sd->data, "old", 3);
        }
    }
    if (prior) {
        item.icc_profile = av_memdup("keep", 4);
        item.icc_profile_size = 4;
    }
    if (variant & 2) av_max_alloc(0);
    printf("read %u %d %u %u ", target, declared, physical, variant);
    colr_bytes((const uint8_t *)tag, 4);
    int ret = mov_read_colr(&c, &io.pub, atom);
    av_max_alloc(SIZE_MAX);
    int64_t used = avio_tell(&io.pub);
    printf(" ret=%d at=%"PRId64" eof=%d error=%d", ret, used, io.pub.eof_reached, io.pub.error);
    /* An interrupted ICC read leaves its unfilled tail uninitialized. Compare
     * what the IO callback actually delivered and the independently stored size. */
    int replacing = !memcmp(tag,"prof",4) && physical >= 4;
    size_t known = used > 4 ? used - 4 : 0;
    if (st) {
        AVCodecParameters *p = st->codecpar;
        const AVPacketSideData *sd = av_packet_side_data_get(p->coded_side_data, p->nb_coded_side_data, AV_PKT_DATA_ICC_PROFILE);
        printf(" stream=%d,%d,%d,%d,%d", p->color_primaries, p->color_trc, p->color_space, p->color_range, !!sd);
        if (sd) {
            printf(" %zu ", sd->size);
            colr_bytes(sd->data, replacing && ret < 0 ? FFMIN(known, sd->size) : sd->size);
        }
    }
    printf(" item=%d,%zu ", !!item.icc_profile, item.icc_profile_size);
    if (item.icc_profile)
        colr_bytes(item.icc_profile, target == 2 && replacing && ret < 0 ? FFMIN(known,item.icc_profile_size) : item.icc_profile_size);
    putchar('\n');
    av_free(item.icc_profile);
    avformat_free_context(fc);
}
void colr_probes_read(void)
{
    const char tags[][4] = { "nclx", "nclc", "prof", "rICC", { 'n',0,'l','x' }, "NCLX" };
    const unsigned physical[] = { 0, 1, 3, 4, 5, 8, 10, 11, 24 };
    for (unsigned t = 0; t < 5; t++)
        for (unsigned k = 0; k < FF_ARRAY_ELEMS(tags); k++)
            for (unsigned i = 0; i < FF_ARRAY_ELEMS(physical); i++)
                for (unsigned variant = 0; variant < 5; variant++)
                    read_case(t, tags[k], 14, physical[i], variant);
    for (unsigned target = 1; target <= 3; target++)
        for (int n = -1; n <= 7; n++)
            for (unsigned v = 0; v < 4; v++)
                read_case(target, "prof", n, 16, v);
}
#elif defined(COLR_WRITE)
#include "libavformat/movenc.c"

void colr_probes_write(void)
{
    const int modes[] = { MODE_MOV, MODE_MP4, MODE_AVIF, MODE_3GP };
    const int values[] = { 0, 2, 9, 16, 22, 65535, -1 };
    static uint8_t profile[] = { 0x12,8,7,0,0x80,0xff,0,0x33,0x4a };
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); m++) {
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); i++) {
            for (unsigned flags = 0; flags < 8; flags++) {
                AVPacketSideData sd = { .type=AV_PKT_DATA_ICC_PROFILE, .data=profile, .size=(flags & 4) ? 0 : sizeof(profile) };
                AVCodecParameters par = { .coded_side_data = &sd, .nb_coded_side_data = !!(flags & 2),
                    .color_primaries = values[i], .color_trc = values[(i + 1) % 7], .color_space = values[(i + 3) % 7],
                    .color_range = i % 4 };
                AVStream st = { .codecpar = &par };
                MOVTrack tr = { .mode = modes[m], .par = &par, .st = &st };
                if (modes[m] == MODE_3GP && (flags & 3) != 3) continue;
                AVIOContext *io;
                uint8_t *bytes;
                avio_open_dyn_buf(&io);
                avio_w8(io, 0x35);
                printf("write %u %u %u ", m, i, flags);
                int ret = mov_write_colr_tag(io, &tr, flags & 1);
                int n = avio_close_dyn_buf(io, &bytes);
                printf(" ret=%d size=%d ", ret, n);
                colr_bytes(bytes,n);
                putchar('\n');
                av_free(bytes);
            }
        }
    }
}
#else
static void capture(void *p, int level, const char *fmt, va_list args)
{
    printf("[%d]",level);
    vprintf(fmt,args);
}
void colr_bytes(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; i++) printf("%02x", data[i]);
}
int main(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture);
    colr_probes_read();
    colr_probes_write();
}
#endif
